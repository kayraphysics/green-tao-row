module

public meta import Lean.Elab.Command
public import GreenTao.RowDefs

/-! The general theorems and the lower bounds use only the three standard axioms. Fails otherwise. -/

open Lean Elab Command in
run_cmd
  for n in [``Grt.Win.need_of_unsat, ``Grt.Win.need_of_unsat_cubes, ``Grt.Win.claims_of_steps, ``Grt.Win.isLeast_of,
      ``Grt.Row.lower, ``Grt.Row.main] do
    let bad := (← liftCoreM (collectAxioms n)).filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless bad.isEmpty do throwError "{n} uses {bad}"
    logInfo m!"{n}: only standard axioms"
