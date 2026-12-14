import Spec
import Warmup
import Conjectures
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.PrivateName

/-!
Basanos Lean 4.36.0 Strict Math Referee — Kernel Statement-Faithfulness & Zero-Axiom Audit.
Locked pre-proof in `TARGET_LOCK.json`.
-/

-- Exact kernel typecheck against locked `Spec.lean`:
example : AletheiaSpec.ImpostorControlProp :=
  impostor_control

example : AletheiaSpec.AlignmentEquivProp :=
  alignment_equiv

example : AletheiaSpec.CalibrationYeungN11Size33Prop :=
  calibration_yeung_n11_size33

example : AletheiaSpec.RecordE2_12_4_Size56Prop :=
  record_e2_12_4_size56

example : AletheiaSpec.Code56V4SymmetryProp :=
  code56_v4_symmetry

open Lean Elab Command in
run_cmd do
  let required : Array Name := #[
    `impostor_control,
    `alignment_equiv,
    `calibration_yeung_n11_size33,
    `record_e2_12_4_size56,
    `code56_v4_symmetry
  ]
  for name in required do
    let _ ← getConstInfo name
    let ax ← collectAxioms name
    if !ax.isEmpty then
      throwError "Unapproved axiom {ax} in headline theorem {name} (zero-axiom policy enforced)"
    logInfo m!"HEADLINE_ZERO_AXIOMS: {name} -> []"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut thmCount : Nat := 0
  let mut defCount : Nat := 0
  for (name, info) in env.constants.toList do
    let inProject := match env.getModuleIdxFor? name |>.bind (env.header.modules[·]?) with
      | some mod =>
        let modStr := mod.module.toString
        modStr == "Spec" ||
          modStr == "Warmup" ||
          modStr == "Conjectures" ||
          modStr.startsWith "Conjectures."
      | none => false
    if inProject then
      match info with
      | .axiomInfo _ =>
        unless allowed.contains name do
          throwError "Unapproved project axiom: {name}"
      | .thmInfo _ =>
        thmCount := thmCount + 1
        for axiomName in ← collectAxioms name do
          unless allowed.contains axiomName do
            throwError "Unapproved axiom {axiomName} in theorem {name}"
      | .defnInfo _ =>
        if !name.isInternal && !isAuxRecursor env name then
          defCount := defCount + 1
          for axiomName in ← collectAxioms name do
            unless allowed.contains axiomName do
              throwError "Unapproved axiom {axiomName} in definition {name}"
      | _ => pure ()
  logInfo m!"PASS: {thmCount} project theorem(s) and {defCount} definition(s) use only propext, Classical.choice, Quot.sound"
