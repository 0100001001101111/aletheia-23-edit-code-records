import Conjectures.Y22

open AletheiaSpec Pilot2BCore Pilot2BOrbitMeta Pilot2BReps

private theorem e3_8_4_eq_0 : listWordEq codeE3_8_4_51_b0 (expandOrbits repsE3_8_4_b0) = true := rfl
private theorem e3_8_4_eq_1 : listWordEq codeE3_8_4_51_b1 (expandOrbits repsE3_8_4_b1) = true := rfl
theorem e3_8_4_eq : listWordEq codeE3_8_4_51 (expandOrbits repsE3_8_4) = true :=
  (eq_expandOrbits_append e3_8_4_eq_0 e3_8_4_eq_1)
theorem e3_8_4_far : allOrbitsFar 4 repsE3_8_4 = true := rfl
