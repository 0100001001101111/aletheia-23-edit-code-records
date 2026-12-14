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

example : AletheiaSpec.ImpostorControlProp := impostor_control
example : AletheiaSpec.WfEquivProp := wf_equiv
example : AletheiaSpec.CalibrationE4_8_6_16Prop := calibration_e4_8_6_16
example : AletheiaSpec.RecordE4_10_5_268Prop := record_e4_10_5_268
example : AletheiaSpec.RecordE4_9_5_112Prop := record_e4_9_5_112
example : AletheiaSpec.RecordE4_13_8_64Prop := record_e4_13_8_64
example : AletheiaSpec.RecordE4_11_6_148Prop := record_e4_11_6_148
example : AletheiaSpec.RecordE4_12_7_88Prop := record_e4_12_7_88
example : AletheiaSpec.RecordE4_14_9_40Prop := record_e4_14_9_40

open Lean Elab Command in
run_cmd do
  let required : Array Name := #[
    `impostor_control,
    `wf_equiv,
    `calibration_e4_8_6_16,
    `record_e4_10_5_268,
    `record_e4_9_5_112,
    `record_e4_13_8_64,
    `record_e4_11_6_148,
    `record_e4_12_7_88,
    `record_e4_14_9_40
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
