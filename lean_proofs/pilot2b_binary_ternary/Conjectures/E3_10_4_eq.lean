import Conjectures.V3_8_4

open AletheiaSpec Pilot2BCore Pilot2BOrbitMeta Pilot2BReps

private theorem e3_10_4_eq_0 : listWordEq codeE3_10_4_231_b0 (expandOrbits repsE3_10_4_b0) = true := rfl
private theorem e3_10_4_eq_1 : listWordEq codeE3_10_4_231_b1 (expandOrbits repsE3_10_4_b1) = true := rfl
private theorem e3_10_4_eq_2 : listWordEq codeE3_10_4_231_b2 (expandOrbits repsE3_10_4_b2) = true := rfl
private theorem e3_10_4_eq_3 : listWordEq codeE3_10_4_231_b3 (expandOrbits repsE3_10_4_b3) = true := rfl
private theorem e3_10_4_eq_4 : listWordEq codeE3_10_4_231_b4 (expandOrbits repsE3_10_4_b4) = true := rfl
private theorem e3_10_4_eq_5 : listWordEq codeE3_10_4_231_b5 (expandOrbits repsE3_10_4_b5) = true := rfl
private theorem e3_10_4_eq_6 : listWordEq codeE3_10_4_231_b6 (expandOrbits repsE3_10_4_b6) = true := rfl
theorem e3_10_4_eq : listWordEq codeE3_10_4_231 (expandOrbits repsE3_10_4) = true :=
  (eq_expandOrbits_append (eq_expandOrbits_append e3_10_4_eq_0 (eq_expandOrbits_append e3_10_4_eq_1 e3_10_4_eq_2)) (eq_expandOrbits_append (eq_expandOrbits_append e3_10_4_eq_3 e3_10_4_eq_4) (eq_expandOrbits_append e3_10_4_eq_5 e3_10_4_eq_6)))
