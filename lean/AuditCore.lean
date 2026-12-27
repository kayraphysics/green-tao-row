module

public meta import Lean.Elab.Command
public import GreenTao.SmallDefs
public import GreenTao.KernelCert

/-! The general theorems and the lower bounds use only the three standard axioms. Fails otherwise. -/

open Lean Elab Command in
run_cmd
  for n in [``Grt.Win.need_of_unsat, ``Grt.Win.need_of_unsat_cubes, ``Grt.Win.claims_of_steps, ``Grt.Win.isLeast_of,
      ``Grt.Row.lower, ``Grt.Row.main, ``Grt.Row.main_small,
      ``Grt.Ker.step_of_follow, ``Grt.Row.main_kernel] do
    let bad := (← liftCoreM (collectAxioms n)).filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless bad.isEmpty do throwError "{n} uses {bad}"
    logInfo m!"{n}: only standard axioms"
