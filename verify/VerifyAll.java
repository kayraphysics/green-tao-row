import java.io.*;
import java.math.BigInteger;
import java.nio.file.*;
import java.security.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;
import java.util.regex.*;

/**
 * All 26 values, checked without Lean and without the SAT solver. Java 17 or later, no other software.
 *
 *     java -Xmx12g verify/VerifyAll.java [--jobs 6] [--upto 25]
 *     java -Xmx12g verify/VerifyAll.java --damage 60       tests that damaged proofs are rejected, with 60 of the files
 *
 * It needs the proof files that certificates/make.py writes to certificates/lrat. "--upto 15" checks only the values for
 * m <= 15. The program reads the table, the colourings and the choice of the values from lean/GreenTao/RowDefs.lean and
 * the split steps from certificates/cases.json, as data. Everything else follows PROOF.md:
 *
 * 1. Lower bounds: the 26 colourings are checked from the definition.
 * 2. Upper bounds: for every step of the table the formula of Section 4 is built here, and the proof file is checked
 *    line by line. Each line must follow from the earlier ones by unit propagation, and the last line must be empty.
 * 3. The step for m must be about a window inside the first N primes and must claim at least m + 1 removals.
 */
public class VerifyAll {
    /** The values for m = 0, ..., M; the largest one is N. */
    static final int M = 25, N = 119;

    /** Table entry: the window from position p with length l needs at least w removals; its member k is taken not blue. */
    record Entry(int p, int l, int w, int k) {}

    @SuppressWarnings("serial")
    static class Rejected extends RuntimeException {
        Rejected(String s) { super(s); }
    }

    static void need(boolean ok, String what) {
        if (!ok) throw new Rejected(what);
    }

    // ---------------------------------------------------------------- the formula

    /** Clauses with literals v or -v, numbered from 1 as in the proof files. */
    static List<int[]> formula(int[] chain, List<Entry> table, int step, int[] split, int word) {
        Entry e = table.get(step);
        need(e.w >= 1 && e.k >= 0 && e.k < e.l && e.p >= 0 && e.p + e.l <= chain.length, "bad table entry " + step);
        int[] q = Arrays.copyOfRange(chain, e.p, e.p + e.l);
        int n = q.length, t = e.w - 1;      // the claim is refuted: assume that at most t members are left out
        List<int[]> f = new ArrayList<>();
        // red(i) = 1 + i,  blue(i) = 1 + n + i,  out(i) = 1 + 2n + i,  s(i, j): at least j of the first i members are out
        java.util.function.IntBinaryOperator s = (i, j) -> 1 + 3 * n + (t + 2) * i + j;
        for (int i = 0; i < n; i++) f.add(new int[] {1 + i, 1 + n + i, 1 + 2 * n + i});
        List<int[]> aps = new ArrayList<>();
        for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) for (int z = 0; z < n; z++)
            if (q[x] < q[y] && q[z] - q[y] == q[y] - q[x]) aps.add(new int[] {x, y, z});
        for (int[] a : aps) f.add(new int[] {-1 - a[0], -1 - a[1], -1 - a[2]});
        for (int[] a : aps) f.add(new int[] {-1 - n - a[0], -1 - n - a[1], -1 - n - a[2]});
        for (int i = 0; i <= n; i++) f.add(new int[] {s.applyAsInt(i, 0)});
        for (int j = 1; j <= t + 1; j++) f.add(new int[] {-s.applyAsInt(0, j)});
        f.add(new int[] {-s.applyAsInt(n, t + 1)});     // at most t in total
        f.add(new int[] {-(1 + n + e.k)});              // red and blue can be exchanged
        for (int i = 0; i < n; i++) for (int j = 0; j <= t + 1; j++) {
            f.add(new int[] {-s.applyAsInt(i, j), s.applyAsInt(i + 1, j)});
            f.add(new int[] {-s.applyAsInt(i + 1, j), 1 + 2 * n + i, s.applyAsInt(i, j)});
        }
        for (int i = 0; i < n; i++) for (int j = 0; j <= t; j++) {
            f.add(new int[] {-(1 + 2 * n + i), -s.applyAsInt(i, j), s.applyAsInt(i + 1, j + 1)});
            f.add(new int[] {-s.applyAsInt(i + 1, j + 1), s.applyAsInt(i, j)});
        }
        for (Entry g : table.subList(0, step)) {        // only earlier statements, and only windows inside this one
            if (g.p < e.p || g.p + g.l > e.p + e.l) continue;
            int from = g.p - e.p, to = from + g.l;
            for (int j = 0; j <= t + 1; j++)
                f.add(j + g.w <= t + 1 ? new int[] {-s.applyAsInt(from, j), s.applyAsInt(to, j + g.w)}
                                       : new int[] {-s.applyAsInt(from, j)});
        }
        int cases = pow3(split.length), rest = word;
        for (int b : split) {                           // the member b is red, blue or out, by the ternary digits of word
            need(b >= 0 && b < n, "bad split of step " + step);
            cases /= 3;
            int type = rest / cases;
            rest %= cases;
            for (int c = 0; c < 3; c++) f.add(new int[] {c == type ? 1 + c * n + b : -(1 + c * n + b)});
        }
        return f;
    }

    static int pow3(int k) {
        return k == 0 ? 1 : 3 * pow3(k - 1);
    }

    // ---------------------------------------------------------------- the proof checker

    /** Reads numbers from a proof file. */
    static class Numbers {
        final InputStream in;
        final byte[] buf = new byte[1 << 16];
        int pos = 0, len = 0;

        Numbers(InputStream in) { this.in = in; }

        int read() throws IOException {
            if (pos == len) {
                len = in.read(buf);
                pos = 0;
                if (len <= 0) { len = 0; return -1; }
            }
            return buf[pos++];
        }

        /** The next number, or null at the end of the file. */
        Integer next() throws IOException {
            int c = read();
            while (c == ' ' || c == '\n' || c == '\r') c = read();
            if (c < 0) return null;
            boolean neg = c == '-';
            if (neg) c = read();
            need(c >= '0' && c <= '9', "not a number");
            long v = 0;
            for (; c >= '0' && c <= '9'; c = read()) {
                v = 10 * v + c - '0';
                need(v < Integer.MAX_VALUE, "number too large");
            }
            need(c == ' ' || c == '\n' || c == '\r' || c < 0, "not a number");
            return (int) (neg ? -v : v);
        }

        int must() throws IOException {
            Integer x = next();
            need(x != null, "the file ends too early");
            return x;
        }
    }

    /** Accepts only if the file derives the empty clause from f. Returns the number of lines used. */
    static int refute(List<int[]> f, InputStream in) throws IOException {
        int vars = 0;
        for (int[] c : f) for (int x : c) vars = Math.max(vars, Math.abs(x));
        int[][] clause = Arrays.copyOf(f.toArray(new int[0][]), Math.max(1024, 2 * f.size()));
        int count = f.size();
        int[] mark = new int[2 * vars + 2];     // mark[literal] == count + 1: this literal is false in the current line
        Numbers r = new Numbers(in);
        int[] lits = new int[16];
        while (true) {
            Integer id = r.next();
            need(id != null, "no empty clause at the end of the file");
            need(id == count + 1, "unexpected line number " + id);
            int size = 0;
            for (int x = r.must(); x != 0; x = r.must()) {
                need(Math.abs(x) <= vars, "unknown variable");
                if (size == lits.length) lits = Arrays.copyOf(lits, 2 * size);
                lits[size++] = x;
            }
            for (int a = 0; a < size; a++) {
                need(mark[code(-lits[a])] != id, "line " + id + " contains a literal and its negation");
                mark[code(lits[a])] = id;       // assume that the new clause is false
            }
            boolean conflict = false;
            for (int h = r.must(); h != 0; h = r.must()) {
                need(h >= 1 && h <= count, "line " + id + " uses an unknown clause");
                if (conflict) continue;
                int unit = 0;
                for (int x : clause[h - 1]) {
                    if (mark[code(x)] == id || x == unit) continue;
                    need(unit == 0, "line " + id + ": clause " + h + " is not a unit clause");
                    unit = x;
                }
                if (unit == 0) conflict = true;
                else mark[code(-unit)] = id;    // unit is true, so its negation is false
            }
            need(conflict, "line " + id + " does not follow");
            if (size == 0) return count + 1 - f.size();
            if (count == clause.length) clause = Arrays.copyOf(clause, 2 * count);
            clause[count++] = Arrays.copyOf(lits, size);
        }
    }

    static int code(int x) {
        return x > 0 ? 2 * x : -2 * x + 1;
    }

    // ---------------------------------------------------------------- the data

    static int[] numbers(String s) {
        return Pattern.compile("\\d+").matcher(s).results().mapToInt(m -> Integer.parseInt(m.group())).toArray();
    }

    /** The text of a definition in RowDefs.lean, from the first bracket to the empty line or the next definition. */
    static String definition(String src, String name) {
        Matcher m = Pattern.compile("^def " + name + " : [^\\n]*?:=\\s*(\\[.*?\\])\\s*\\n\\s*(?:/--|theorem|def)", Pattern.DOTALL | Pattern.MULTILINE).matcher(src);
        need(m.find(), "no definition of " + name);
        return m.group(1);
    }

    static boolean noProgression(Set<Integer> s) {
        for (int x : s) for (int y : s) if (x < y && s.contains(2 * y - x)) return false;
        return true;
    }

    static class Data {
        final List<Integer> primes = new ArrayList<>();
        final int[] chain;
        final List<Entry> table = new ArrayList<>();
        final int[] value = new int[M + 1], use = new int[M + 1];
        final Map<Integer, int[]> split = new HashMap<>();
        final Map<String, String> sums = new HashMap<>();

        Data(Path root) throws IOException {
            String src = Files.readString(root.resolve("lean/GreenTao/RowDefs.lean"));
            for (int p = 2; primes.size() < N; p++) if (BigInteger.valueOf(p).isProbablePrime(50)) primes.add(p);
            // the odd primes: 6k+1 descending, then 3, then 6k+5 ascending
            List<Integer> c = new ArrayList<>();
            for (int p : primes) if (p % 6 == 1) c.add(0, p);
            c.add(3);
            for (int p : primes) if (p % 6 == 5) c.add(p);
            chain = c.stream().mapToInt(x -> x).toArray();
            need(Arrays.equals(chain, numbers(definition(src, "C"))), "the list C is different");
            int[] a = numbers(definition(src, "T"));
            need(a.length % 4 == 0, "table");
            for (int i = 0; i < a.length; i += 4) table.add(new Entry(a[i], a[i + 1], a[i + 2], a[i + 3]));
            int[] j = numbers(definition(src, "J"));
            need(j.length == 2 * M + 2, "list J");
            for (int m = 0; m <= M; m++) { value[m] = j[2 * m]; use[m] = j[2 * m + 1]; }
            colourings(definition(src, "wit"));
            String js = Files.readString(root.resolve("certificates/cases.json"));
            Matcher m = Pattern.compile("\"(\\d+)\"\\s*:\\s*\\[([^\\]]*)\\]").matcher(js);
            while (m.find()) split.put(Integer.parseInt(m.group(1)), numbers(m.group(2)));
            for (String l : Files.readAllLines(root.resolve("certificates/sha256.txt"))) sums.put(l.split("\\s+")[1], l.split("\\s+")[0]);
        }

        /** Lower bounds: red and blue primes among the first N - 1, at most m left out. */
        void colourings(String wit) {
            List<int[]> parts = Pattern.compile("\\[([\\d,\\s]+)\\]").matcher(wit).results().map(r -> numbers(r.group(1))).toList();
            need(parts.size() == 2 * M + 2, "colourings");
            for (int m = 0; m <= M; m++) {
                Set<Integer> red = new HashSet<>(), blue = new HashSet<>(), out = new HashSet<>(primes.subList(0, value[m] - 1));
                for (int x : parts.get(2 * m)) need(out.remove(x) && red.add(x), "colouring for m = " + m);
                for (int x : parts.get(2 * m + 1)) need(out.remove(x) && blue.add(x), "colouring for m = " + m);
                need(noProgression(red) && noProgression(blue) && out.size() <= m, "colouring for m = " + m);
            }
        }

        /** The steps that the values up to m = upto depend on. */
        SortedSet<Integer> steps(int upto) {
            TreeSet<Integer> todo = new TreeSet<>(), done = new TreeSet<>();
            for (int m = 0; m <= upto; m++) {
                Entry e = table.get(use[m]);
                need(e.w >= m + 1, "the step for m = " + m + " claims too little");
                for (int i = e.p; i < e.p + e.l; i++) need(chain[i] <= primes.get(value[m] - 1), "the window for m = " + m + " is too large");
                todo.add(use[m]);
            }
            while (!todo.isEmpty()) {
                int i = todo.pollLast();
                done.add(i);
                Entry e = table.get(i);
                for (int g = 0; g < i; g++)
                    if (table.get(g).p >= e.p && table.get(g).p + table.get(g).l <= e.p + e.l) todo.add(g);
            }
            return done;
        }
    }

    record Job(String name, int step, int word) {}

    static boolean accepts(List<int[]> f, byte[] proof) throws IOException {
        try {
            refute(f, new ByteArrayInputStream(proof));
            return true;
        } catch (Rejected e) {
            return false;
        }
    }

    /**
     * What two cases of a step have in common: clauses that differ are replaced by the first clause, which adds nothing.
     * A proof that needs only the common part is a correct proof for both cases.
     */
    static List<int[]> common(List<int[]> f, List<int[]> g) {
        List<int[]> c = new ArrayList<>(f);
        for (int i = 0; i < c.size(); i++) if (i >= g.size() || !Arrays.equals(f.get(i), g.get(i))) c.set(i, f.get(0));
        return c;
    }

    /** Damaged or misused proofs must be rejected. */
    static void damaged(Data d, List<Job> list, int count, Path root) throws IOException {
        int tests = 0, wrong = 0;
        for (int k = 0; k < Math.min(count, list.size()); k++) {
            Job j = list.get((int) ((long) k * list.size() / Math.min(count, list.size())));
            byte[] b = Files.readAllBytes(root.resolve("certificates/lrat/" + j.name + ".lrat"));
            int[] s = d.split.getOrDefault(j.step, new int[0]);
            int from = b.length / 2;                                // a line in the middle: from ... to
            while (from > 0 && b[from - 1] != '\n') from--;
            int to = from;
            while (b[to++] != '\n') { }
            ByteArrayOutputStream without = new ByteArrayOutputStream(), twice = new ByteArrayOutputStream();
            without.write(b, 0, from);
            without.write(b, to, b.length - to);
            twice.write(b, 0, to);
            twice.write(b, from, b.length - from);
            Entry e = d.table.get(j.step);
            List<Entry> raised = new ArrayList<>(d.table), alone = new ArrayList<>(d.table);
            raised.set(j.step, new Entry(e.p, e.l, e.w + 1, e.k));
            for (int h = 0; h < j.step; h++) alone.set(h, new Entry(-1, 0, 0, 0));
            List<int[]> f = formula(d.chain, d.table, j.step, s, j.word);
            int other = s.length > 0 ? j.step : j.step > 0 ? j.step - 1 : 1;
            List<int[]> fewer = formula(d.chain, alone, j.step, s, j.word);     // the same if no earlier window lies inside
            List<int[]> g = formula(d.chain, d.table, other, s, s.length > 0 ? (j.word + 1) % pow3(s.length) : 0);
            boolean[] got = {
                !accepts(f, b), accepts(f, Arrays.copyOf(b, from)), accepts(f, without.toByteArray()), to < b.length && accepts(f, twice.toByteArray()),
                accepts(f, new byte[0]), accepts(g, b) && !accepts(common(f, g), b),
                accepts(formula(d.chain, raised, j.step, s, j.word), b),
                fewer.size() < f.size() && accepts(fewer, b)};
            String[] what = {"intact", "second half missing", "one line missing", "one line twice", "empty", "used for another step or case",
                "claim raised by one", "earlier statements removed"};
            for (int i = 0; i < got.length; i++) {
                tests++;
                if (got[i]) { wrong++; System.out.println("UNEXPECTED " + j.name + ": " + what[i]); }
            }
        }
        System.out.println(tests + " tests with intact and damaged proofs, " + wrong + " unexpected results");
        if (wrong > 0) System.exit(1);
    }

    public static void main(String[] args) throws Exception {
        int jobs = Math.max(1, Runtime.getRuntime().availableProcessors() / 2), upto = M, damage = 0;
        Path root = Path.of("").toAbsolutePath();
        for (int i = 0; i < args.length; i += 2) {
            need(i + 1 < args.length, "missing value of " + args[i]);
            switch (args[i]) {
                case "--jobs" -> jobs = Integer.parseInt(args[i + 1]);
                case "--upto" -> upto = Integer.parseInt(args[i + 1]);
                case "--damage" -> damage = Integer.parseInt(args[i + 1]);
                case "--root" -> root = Path.of(args[i + 1]);
                default -> throw new Rejected("unknown option " + args[i]);
            }
        }
        need(upto >= 0 && upto <= M, "--upto must be between 0 and " + M);
        Data d = new Data(root);
        System.out.println("lower bounds: all " + (M + 1) + " colourings are correct");
        List<Job> list = new ArrayList<>();
        SortedSet<Integer> steps = d.steps(upto);
        for (int i : steps) {
            int[] s = d.split.getOrDefault(i, new int[0]);
            for (int c = 0; c < pow3(s.length); c++) list.add(new Job("s" + i + (s.length > 0 ? "_" + c : ""), i, c));
        }
        if (damage > 0) { damaged(d, list, damage, root); return; }
        System.out.println("upper bounds: " + steps.size() + " steps, " + list.size() + " proof files");
        ExecutorService pool = Executors.newFixedThreadPool(jobs);
        AtomicInteger done = new AtomicInteger(), same = new AtomicInteger();
        AtomicLong lines = new AtomicLong(), bytes = new AtomicLong();
        ConcurrentLinkedQueue<String> bad = new ConcurrentLinkedQueue<>();
        Path lrat = root.resolve("certificates/lrat");
        long t0 = System.nanoTime();
        for (Job j : list) pool.submit(() -> {
            Path file = lrat.resolve(j.name + ".lrat");
            try {
                MessageDigest sha = MessageDigest.getInstance("SHA-256");
                try (InputStream in = new DigestInputStream(Files.newInputStream(file), sha)) {
                    lines.addAndGet(refute(formula(d.chain, d.table, j.step, d.split.getOrDefault(j.step, new int[0]), j.word), in));
                    in.transferTo(OutputStream.nullOutputStream());
                }
                bytes.addAndGet(Files.size(file));
                if (HexFormat.of().formatHex(sha.digest()).equals(d.sums.get(j.name + ".lrat"))) same.incrementAndGet();
            } catch (Throwable e) {
                bad.add(j.name + ": " + (e instanceof Rejected ? e.getMessage() : e.toString()));
            }
            int k = done.incrementAndGet();
            if (k % 100 == 0) System.out.printf("%d/%d  %.0f s%n", k, list.size(), (System.nanoTime() - t0) / 1e9);
        });
        pool.shutdown();
        pool.awaitTermination(30, TimeUnit.DAYS);
        for (String s : bad) System.out.println("REJECTED " + s);
        System.out.printf("%d of %d proofs accepted, %d lines, %.1f GB, %.0f s%n", list.size() - bad.size(), list.size(), lines.get(), bytes.get() / 1e9, (System.nanoTime() - t0) / 1e9);
        System.out.printf("%d of %d files have the published SHA-256 sum%n", same.get(), list.size());
        if (!bad.isEmpty() || done.get() != list.size()) System.exit(1);
        System.out.println("grt(2^m;3,3) for m = 0, ..., " + upto + ": " + Arrays.toString(Arrays.copyOf(d.value, upto + 1)));
    }
}
