module

public import GreenTao.Kernel
public import GreenTao.KernelDefs
public meta import GreenTao.Kernel
public meta import GreenTao.KernelDefs
public meta import Lean.Elab.Tactic.Basic

/-!
# Reading a certificate

`kernel_cert "file"` proves `Step C TK i`. It reads an LRAT file, stores its clauses in a `Tree` and splits the check into
parts, each of which the kernel evaluates. Nothing here has to be trusted: the kernel checks the resulting proof.
-/

open Lean Meta Elab Tactic Grt.Ker Grt.Row

public meta section

namespace Grt.Ker

/-- The binary tree in which leaf `i` is found by the binary digits of `i`, lowest first. -/
partial def treeExpr (a : Array Nat) (off step : Nat) : Expr :=
  if off + step ≥ a.size then mkApp (mkConst ``Tree.leaf) (mkRawNatLit (a.getD off 0))
  else mkApp2 (mkConst ``Tree.node) (treeExpr a off (2 * step)) (treeExpr a (off + step) (2 * step))

def litBit (V : Nat) (s : String) : Nat := let z := s.toInt!; if z > 0 then z.toNat - 1 else V + (-z).toNat - 1

def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
def isTrue' (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``true)

def aux (type value : Expr) : MetaM Expr := do
  let n ← mkAuxDeclName `part
  addDecl <| .thmDecl { name := n, levelParams := [], type, value }
  return mkConst n

/-- Number of clauses per part. Larger parts are faster, but need more memory. -/
def partSize : Nat := 1000

elab "kernel_cert" file:str : tactic => do
  let goal ← getMainGoal
  let_expr Grt.Win.Step cE tE iE := ← instantiateMVars (← goal.getType) | throwError "not a step"
  let some i ← getNatValue? iE | throwError "not a number"
  unless tE.isConstOf ``TK do throwError "not the table TK"
  -- the clauses of the step
  let cs := stepClauses C TK i
  let V := cs.foldl (fun a c => c.foldl (fun a l => max a (l.1 + 1)) a) 0
  let w := 2 * V
  let mut cl : Array Nat := #[0]
  for c in cs do cl := cl.push (mask V c)
  let m := cs.length
  -- the certificate
  let path := (System.FilePath.mk (← getFileName)).parent.getD "." / file.getString
  let mut hs : Array Nat := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line ≠ "" then
      let (a, b) := (line.splitOn " ").tail!.span (· ≠ "0")
      cl := cl.push (a.foldl (fun x s => if s == "" then x else x ||| 1 <<< litBit V s) 0)
      hs := hs.push ((b.filter fun s => s ≠ "0" && s ≠ "").foldr (fun s x => x <<< 20 ||| s.toNat!) 0)
  -- the tree
  let leaves := (Array.range ((cl.size + 127) / 128)).map fun k =>
    (List.range 128).foldl (fun a j => a ||| cl.getD (128 * k + j) 0 <<< (w * j)) 0
  let dN ← mkAuxDeclName `tree
  addDecl <| .defnDecl { name := dN, levelParams := [], type := mkConst ``Tree, value := treeExpr leaves 0 1, hints := .abbrev, safety := .safe }
  let D := mkConst dN
  let [vE, wE, mE] := [V, w, 2 ^ w - 1].map mkRawNatLit | unreachable!
  let L := mkApp3 (mkConst ``look) wE mE D
  -- the parts
  let hM ← do
    let t := (← instantiateForall (← inferType (mkApp6 (mkConst ``follow_of_go) vE wE mE (mkRawNatLit 0) (mkRawNatLit 0) D)) #[mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)]).bindingDomain!
    aux t rflTrue
  let n := cl.size
  let mut proof? : Option Expr := none
  let mut k := 0
  while k < hs.size do
    let k' := min hs.size (k + partSize)
    let a := mkRawNatLit (m + 1 + k)
    let b := mkRawNatLit (m + 1 + k')
    let l := (hs.extract k k').foldr (fun h e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit h) e)
      (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
    let p ← aux (mkAppN (mkConst ``Follow) #[vE, wE, mE, D, a, b])
      (mkAppN (mkConst ``follow_of_go) #[vE, wE, mE, a, b, D, l, hM, rflTrue])
    proof? := some <| match proof? with
      | none => p
      | some q => mkAppN (mkConst ``Follow.trans) #[vE, wE, mE, D, mkRawNatLit (m + 1), a, b, q, p]
    k := k'
  let some proof := proof? | throwError "empty certificate"
  let hi ← aux (isTrue' (mkAppN (mkConst ``init) #[vE, L, mkRawNatLit (m + 1), mkApp3 (mkConst ``stepClauses) cE tE iE, mkRawNatLit 1])) rflTrue
  let zero := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 0)
  goal.assign <| mkAppN (mkConst ``step_of_follow) #[cE, tE, iE, vE, wE, mE, mkRawNatLit m, mkRawNatLit (n - 2), D, rflTrue, zero, hi, proof, zero]

end Grt.Ker
