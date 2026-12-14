import Spec
import Conjectures.Core
import Conjectures.OrbitMeta
import Conjectures.Reps
import Conjectures.Cal16
import Conjectures.E4_14_9
import Conjectures.E4_13_8
import Conjectures.E4_12_7
import Conjectures.E4_9_5_eq
import Conjectures.E4_9_5_0
import Conjectures.E4_9_5_1
import Conjectures.E4_11_6_eq
import Conjectures.E4_11_6_0
import Conjectures.E4_11_6_1
import Conjectures.E4_10_5_eq
import Conjectures.E4_10_5_0
import Conjectures.E4_10_5_1
import Conjectures.E4_10_5_2
import Conjectures.E4_10_5_3

/-!
Root module assembling all 7 zero-axiom (`[]`) certified quaternary DNA (`q = 4`) code theorems for Pilot 2C.
Every literal list has ≤ 28 elements and zero `maxRecDepth` overrides are used anywhere.
-/

open AletheiaSpec Pilot2CCore Pilot2COrbitMeta Pilot2CReps

private theorem one_le_five : 1 ≤ 5 :=
  Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 1))))

private theorem one_le_six : 1 ≤ 6 := Nat.le_succ_of_le one_le_five
private theorem one_le_seven : 1 ≤ 7 := Nat.le_succ_of_le one_le_six
private theorem one_le_eight : 1 ≤ 8 := Nat.le_succ_of_le one_le_seven
private theorem one_le_nine : 1 ≤ 9 := Nat.le_succ_of_le one_le_eight

theorem calibration_e4_8_6_16 : AletheiaSpec.CalibrationE4_8_6_16Prop :=
  validFixed_of_allFar 4 8 6 16 one_le_six calE4_8_6_16 rfl rfl cal16_all_far

private theorem e4_10_5_far : allOrbitsFar .a4r 5 repsE4_10_5_268 = true :=
  allOrbitsFar_of_batch .a4r 5 3 repsE4_10_5_268 e4_10_5_s0
    (allOrbitsFar_step_drop .a4r 5 3 3 repsE4_10_5_268 e4_10_5_s1
      (allOrbitsFar_step_drop .a4r 5 6 3 repsE4_10_5_268 e4_10_5_s2 e4_10_5_tail))

theorem record_e4_10_5_268 : AletheiaSpec.RecordE4_10_5_268Prop :=
  validFixed_of_orbits .a4r 4 10 5 268 one_le_five codeE4_10_5_268 repsE4_10_5_268
    e4_10_5_eq
    (len_of_orbits e4_10_5_eq e4_10_5_len)
    (allFixedOk4_of_orbits e4_10_5_eq e4_10_5_ok)
    e4_10_5_far

private theorem e4_9_5_far : allOrbitsFar .a4 5 repsE4_9_5_112 = true :=
  allOrbitsFar_of_batch .a4 5 4 repsE4_9_5_112 e4_9_5_s0 e4_9_5_tail

theorem record_e4_9_5_112 : AletheiaSpec.RecordE4_9_5_112Prop :=
  validFixed_of_orbits .a4 4 9 5 112 one_le_five codeE4_9_5_112 repsE4_9_5_112
    e4_9_5_eq
    (len_of_orbits e4_9_5_eq e4_9_5_len)
    (allFixedOk4_of_orbits e4_9_5_eq e4_9_5_ok)
    e4_9_5_far

theorem record_e4_13_8_64 : AletheiaSpec.RecordE4_13_8_64Prop :=
  validFixed_of_orbits .s4t 4 13 8 64 one_le_eight codeE4_13_8_64 repsE4_13_8_64
    e4_13_8_eq
    (len_of_orbits e4_13_8_eq e4_13_8_len)
    (allFixedOk4_of_orbits e4_13_8_eq e4_13_8_ok)
    e4_13_8_far

private theorem e4_11_6_far : allOrbitsFar .s4t 6 repsE4_11_6_148 = true :=
  allOrbitsFar_of_batch .s4t 6 3 repsE4_11_6_148 e4_11_6_s0 e4_11_6_tail

theorem record_e4_11_6_148 : AletheiaSpec.RecordE4_11_6_148Prop :=
  validFixed_of_orbits .s4t 4 11 6 148 one_le_six codeE4_11_6_148 repsE4_11_6_148
    e4_11_6_eq
    (len_of_orbits e4_11_6_eq e4_11_6_len)
    (allFixedOk4_of_orbits e4_11_6_eq e4_11_6_ok)
    e4_11_6_far

theorem record_e4_12_7_88 : AletheiaSpec.RecordE4_12_7_88Prop :=
  validFixed_of_orbits .a4r 4 12 7 88 one_le_seven codeE4_12_7_88 repsE4_12_7_88
    e4_12_7_eq
    (len_of_orbits e4_12_7_eq e4_12_7_len)
    (allFixedOk4_of_orbits e4_12_7_eq e4_12_7_ok)
    e4_12_7_far

theorem record_e4_14_9_40 : AletheiaSpec.RecordE4_14_9_40Prop :=
  validFixed_of_orbits .a4r 4 14 9 40 one_le_nine codeE4_14_9_40 repsE4_14_9_40
    e4_14_9_eq
    (len_of_orbits e4_14_9_eq e4_14_9_len)
    (allFixedOk4_of_orbits e4_14_9_eq e4_14_9_ok)
    e4_14_9_far
