import Conjectures.E4_14_9

open AletheiaSpec Pilot2CCore Pilot2COrbitMeta Pilot2CReps

private theorem e4_13_8_eq_0 : listWordEq codeE4_13_8_64_b0 (expandOrbits .s4t repsE4_13_8_64_b0) = true := rfl
private theorem e4_13_8_len_0 : orbitsTotalLen .s4t repsE4_13_8_64_b0 = 28 := rfl
private theorem e4_13_8_ok_0 : allFixedOk 4 13 repsE4_13_8_64_b0 = true := rfl
private theorem e4_13_8_eq_1 : listWordEq codeE4_13_8_64_b1 (expandOrbits .s4t repsE4_13_8_64_b1) = true := rfl
private theorem e4_13_8_len_1 : orbitsTotalLen .s4t repsE4_13_8_64_b1 = 24 := rfl
private theorem e4_13_8_ok_1 : allFixedOk 4 13 repsE4_13_8_64_b1 = true := rfl
private theorem e4_13_8_eq_2 : listWordEq codeE4_13_8_64_b2 (expandOrbits .s4t repsE4_13_8_64_b2) = true := rfl
private theorem e4_13_8_len_2 : orbitsTotalLen .s4t repsE4_13_8_64_b2 = 12 := rfl
private theorem e4_13_8_ok_2 : allFixedOk 4 13 repsE4_13_8_64_b2 = true := rfl
theorem e4_13_8_eq : listWordEq codeE4_13_8_64 (expandOrbits .s4t repsE4_13_8_64) = true :=
  (eq_expandOrbits_append e4_13_8_eq_0 (eq_expandOrbits_append e4_13_8_eq_1 e4_13_8_eq_2))
theorem e4_13_8_len : orbitsTotalLen .s4t repsE4_13_8_64 = 64 :=
  (orbitsTotalLen_combine (m1 := 28) (m2 := 36) e4_13_8_len_0 (orbitsTotalLen_combine (m1 := 24) (m2 := 12) e4_13_8_len_1 e4_13_8_len_2))
theorem e4_13_8_ok : allFixedOk 4 13 repsE4_13_8_64 = true :=
  (allFixedOk_append e4_13_8_ok_0 (allFixedOk_append e4_13_8_ok_1 e4_13_8_ok_2))
theorem e4_13_8_far : allOrbitsFar .s4t 8 repsE4_13_8_64 = true := rfl
