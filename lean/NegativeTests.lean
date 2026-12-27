import GreenTao.RowDefs

/-! Damaged certificates must be rejected. Run after certificates/make.py:
`lake env lean --run NegativeTests.lean ../certificates/lrat s120 s170 s200 s275_1` -/

open Grt.Win Grt.Row Std.Tactic.BVDecide

/-- The table with the claim of entry `i` raised by one. -/
def raised (i : Nat) : List Entry := T.set i (let e := T.getD i (0, 0, 0, 0); (e.1, e.2.1, e.2.2.1 + 1, e.2.2.2))
/-- The table without the entries before `i`. -/
def alone (i : Nat) : List Entry := List.replicate i (0, 0, 0, 0) ++ T.drop i
/-- The cases file, as in certificates/cases.json. -/
def branch (cases : String) (i : Nat) : List Nat :=
  match cases.splitOn s!"\"{i}\": [" with
  | _ :: r :: _ => (((r.splitOn "]").headD "").splitOn ", ").filterMap String.toNat?
  | _ => []

def main (args : List String) : IO UInt32 := do
  let dir :: names := args | throw (IO.userError "arguments: <folder> <names>")
  let cases ← IO.FS.readFile s!"{dir}/../cases.json"
  let mut bad := 0
  for f in names do
    let cert ← IO.FS.readFile s!"{dir}/{f}.lrat"
    let parts := (f.drop 1).toString.splitOn "_"
    let i := (parts.headD "").toNat!
    let c := (parts.getD 1 "0").toNat!
    let cnf (T : List Entry) (i c : Nat) := if parts.length == 2 then caseCnf C T i (branch cases i) c else stepCnf C T i
    let ls := cert.splitOn "\n"
    let n := ls.length
    let tests : List (String × Bool × Std.Sat.CNF Nat × String) := [
      ("intact", true, cnf T i c, cert),
      ("second half missing", false, cnf T i c, "\n".intercalate (ls.take (n / 2))),
      ("one line missing", false, cnf T i c, "\n".intercalate (ls.take (n / 3) ++ ls.drop (n / 3 + 1))),
      ("empty", false, cnf T i c, ""),
      ("used for another step or case", false, if parts.length == 2 then cnf T i (c + 1) else cnf T (i + 1) c, cert),
      ("claim raised by one", false, cnf (raised i) i c, cert),
      ("earlier statements removed", false, cnf (alone i) i c, cert)]
    for (what, want, f', p) in tests do
      let got := Reflect.verifyCert f' p
      IO.println s!"{f}: {what}: {if got then "accepted" else "rejected"}{if got == want then "" else "   UNEXPECTED"}"
      if got != want then bad := bad + 1
  IO.println s!"unexpected results: {bad}"
  return if bad == 0 then 0 else 1
