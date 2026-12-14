import Conjectures.E3_9_4

open AletheiaSpec Pilot2BCore Pilot2BOrbitMeta Pilot2BReps

private theorem v3_8_4_eq_0 : listWordEq codeV3_8_4_55_b0 (expandOrbits repsV3_8_4_b0) = true := rfl
private theorem v3_8_4_eq_1 : listWordEq codeV3_8_4_55_b1 (expandOrbits repsV3_8_4_b1) = true := rfl
theorem v3_8_4_eq : listWordEq codeV3_8_4_55 (expandOrbits repsV3_8_4) = true :=
  (eq_expandOrbits_append v3_8_4_eq_0 v3_8_4_eq_1)
theorem v3_8_4_far : allOrbitsFar 4 repsV3_8_4 = true := rfl
