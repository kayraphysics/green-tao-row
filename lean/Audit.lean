module

public meta import Lean.Elab.Command
public import GreenTao.Row

/-! The main theorem uses the three standard axioms and one `native_decide` axiom per certificate. Fails otherwise. -/

#check @Grt.Row.grt_values
example : Grt.Row.values = [23, 31, 39, 41, 47, 53, 55, 60, 62, 67, 71, 73, 82, 83, 86, 88, 92, 96, 99, 101, 103, 105, 111, 113, 115, 119] := rfl

open Lean Elab Command in
run_cmd
  let ax ← liftCoreM (collectAxioms ``Grt.Row.grt_values)
  let nd := ax.filter fun a => (a.toString.splitOn "._native.native_decide.ax").length > 1
  let bad := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a || nd.contains a)
  unless bad.isEmpty do throwError "unexpected axioms: {bad}"
  logInfo m!"axioms: {ax.size - nd.size} standard, {nd.size} from native_decide"
