import Conjectures.E3_8_4

open AletheiaSpec Pilot2BCore Pilot2BOrbitMeta Pilot2BReps

private theorem e3_9_4_eq_0 : listWordEq codeE3_9_4_105_b0 (expandOrbits repsE3_9_4_b0) = true := rfl
private theorem e3_9_4_eq_1 : listWordEq codeE3_9_4_105_b1 (expandOrbits repsE3_9_4_b1) = true := rfl
private theorem e3_9_4_eq_2 : listWordEq codeE3_9_4_105_b2 (expandOrbits repsE3_9_4_b2) = true := rfl
private theorem e3_9_4_eq_3 : listWordEq codeE3_9_4_105_b3 (expandOrbits repsE3_9_4_b3) = true := rfl
theorem e3_9_4_eq : listWordEq codeE3_9_4_105 (expandOrbits repsE3_9_4) = true :=
  (eq_expandOrbits_append (eq_expandOrbits_append e3_9_4_eq_0 e3_9_4_eq_1) (eq_expandOrbits_append e3_9_4_eq_2 e3_9_4_eq_3))
theorem e3_9_4_far : allOrbitsFar 4 repsE3_9_4 = true := rfl
