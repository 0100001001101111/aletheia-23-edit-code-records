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
example : AletheiaSpec.CalibrationE3_7_4_22Prop := calibration_e3_7_4_22
example : AletheiaSpec.RecordE3_8_4_51Prop := record_e3_8_4_51
example : AletheiaSpec.RecordE3_9_4_105Prop := record_e3_9_4_105
example : AletheiaSpec.RecordE3_10_4_231Prop := record_e3_10_4_231
example : AletheiaSpec.RecordE2_16_5_80Prop := record_e2_16_5_80
example : AletheiaSpec.RecordV2_12_4_68Prop := record_v2_12_4_68
example : AletheiaSpec.RecordV3_8_4_55Prop := record_v3_8_4_55

open Lean Elab Command in
run_cmd do
  let required : Array Name := #[
    `impostor_control,
    `wf_equiv,
    `calibration_e3_7_4_22,
    `record_e3_8_4_51,
    `record_e3_9_4_105,
    `record_e3_10_4_231,
    `record_e2_16_5_80,
    `record_v2_12_4_68,
    `record_v3_8_4_55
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
