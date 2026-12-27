module

public meta import Lean.Elab.Command
public import GreenTao.KernelRow

/-! The main theorem for m ≤ 12 in the kernel version uses only the three standard axioms. Fails otherwise. -/

#check @Grt.Row.grt_values_kernel
example : Grt.Row.kernelValues = [23, 31, 39, 41, 47, 53, 55, 60, 62, 67, 71, 73, 82] := rfl

open Lean Elab Command in
run_cmd
  let ax ← liftCoreM (collectAxioms ``Grt.Row.grt_values_kernel)
  let bad := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
  unless bad.isEmpty do throwError "unexpected axioms: {bad}"
  logInfo m!"axioms: {ax}"
