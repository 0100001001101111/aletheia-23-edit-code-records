import Spec
import Conjectures.Core
import Conjectures.OrbitMeta
import Conjectures.Reps
import Conjectures.Y22
import Conjectures.E3_8_4
import Conjectures.E3_9_4
import Conjectures.V3_8_4
import Conjectures.E3_10_4_eq
import Conjectures.E3_10_4_0
import Conjectures.E3_10_4_1
import Conjectures.E3_10_4_2
import Conjectures.V2_12_4_0
import Conjectures.V2_12_4_1
import Conjectures.E2_16_5_0
import Conjectures.E2_16_5_1
import Conjectures.E2_16_5_2
import Conjectures.E2_16_5_3
import Conjectures.E2_16_5_4
import Conjectures.E2_16_5_5
import Conjectures.E2_16_5_6

/-!
Root module assembling all 7 zero-axiom (`[]`) certified code theorems for Pilot 2B.
Every literal list and every `rfl` across the entire project has depth ≤ 36.
-/

open AletheiaSpec Pilot2BCore Pilot2BOrbitMeta Pilot2BReps

private theorem one_le_four : 1 ≤ 4 :=
  Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 1)))

private theorem one_le_five : 1 ≤ 5 :=
  Nat.le_succ_of_le one_le_four

theorem calibration_e3_7_4_22 : AletheiaSpec.CalibrationE3_7_4_22Prop :=
  validFixed_of_allFar 3 7 4 22 one_le_four yeungE3_7_4_22 rfl rfl y22_all_far

theorem record_e3_8_4_51 : AletheiaSpec.RecordE3_8_4_51Prop :=
  validFixed_of_orbits 3 8 4 51 one_le_four codeE3_8_4_51 repsE3_8_4
    e3_8_4_eq
    (len_of_orbits e3_8_4_eq rfl)
    (allFixedOk3_of_orbits e3_8_4_eq rfl)
    e3_8_4_far

theorem record_e3_9_4_105 : AletheiaSpec.RecordE3_9_4_105Prop :=
  validFixed_of_orbits 3 9 4 105 one_le_four codeE3_9_4_105 repsE3_9_4
    e3_9_4_eq
    (len_of_orbits e3_9_4_eq rfl)
    (allFixedOk3_of_orbits e3_9_4_eq rfl)
    e3_9_4_far

private theorem e3_10_4_far : allOrbitsFar 4 repsE3_10_4 = true :=
  (allOrbitsFar_step_drop 4 0 6 repsE3_10_4 e3_10_4_s0 (allOrbitsFar_step_drop 4 6 8 repsE3_10_4 e3_10_4_s1 e3_10_4_tail))

theorem record_e3_10_4_231 : AletheiaSpec.RecordE3_10_4_231Prop :=
  validFixed_of_orbits 3 10 4 231 one_le_four codeE3_10_4_231 repsE3_10_4
    e3_10_4_eq
    (len_of_orbits e3_10_4_eq rfl)
    (allFixedOk3_of_orbits e3_10_4_eq rfl)
    e3_10_4_far

private theorem e2_16_5_len : codeE2_16_5_80.length = 80 :=
  len_append (m1 := 30) (m2 := 50) rfl (len_append (m1 := 30) (m2 := 20) rfl rfl)

private theorem e2_16_5_ok : allFixedOk 2 16 codeE2_16_5_80 = true :=
  allFixedOk_append rfl (allFixedOk_append rfl rfl)

private theorem e2_16_5_far : allFar 5 codeE2_16_5_80 = true :=
  allFar_append 5 e2_16_5_b0_far
    (allFar_append 5 e2_16_5_b1_far e2_16_5_b2_far e2_16_5_c12)
    (farCross_append_right 5 e2_16_5_c01 e2_16_5_c02)

theorem record_e2_16_5_80 : AletheiaSpec.RecordE2_16_5_80Prop :=
  validFixed_of_allFar 2 16 5 80 one_le_five codeE2_16_5_80 e2_16_5_len e2_16_5_ok e2_16_5_far

private theorem v2_12_4_len : codeV2_12_4_68.length = 68 :=
  len_append (m1 := 34) (m2 := 34) rfl rfl

private theorem v2_12_4_ok : allVarOk 2 12 codeV2_12_4_68 = true :=
  allVarOk_append rfl rfl

private theorem v2_12_4_far : allFar 4 codeV2_12_4_68 = true :=
  allFar_append 4 v2_12_4_b0_far v2_12_4_b1_far v2_12_4_cross

theorem record_v2_12_4_68 : AletheiaSpec.RecordV2_12_4_68Prop :=
  validVar_of_allFar 2 12 4 68 one_le_four codeV2_12_4_68 v2_12_4_len v2_12_4_ok v2_12_4_far

theorem record_v3_8_4_55 : AletheiaSpec.RecordV3_8_4_55Prop :=
  validVar_of_orbits 3 8 4 55 one_le_four codeV3_8_4_55 repsV3_8_4
    v3_8_4_eq
    (len_of_orbits v3_8_4_eq rfl)
    (allVarOk3_of_orbits v3_8_4_eq rfl)
    v3_8_4_far
