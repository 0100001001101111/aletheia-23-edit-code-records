import Conjectures.Cal16

open AletheiaSpec Pilot2CCore Pilot2COrbitMeta Pilot2CReps

private theorem e4_14_9_eq_0 : listWordEq codeE4_14_9_40_b0 (expandOrbits .a4r repsE4_14_9_40_b0) = true := rfl
private theorem e4_14_9_len_0 : orbitsTotalLen .a4r repsE4_14_9_40_b0 = 28 := rfl
private theorem e4_14_9_ok_0 : allFixedOk 4 14 repsE4_14_9_40_b0 = true := rfl
private theorem e4_14_9_eq_1 : listWordEq codeE4_14_9_40_b1 (expandOrbits .a4r repsE4_14_9_40_b1) = true := rfl
private theorem e4_14_9_len_1 : orbitsTotalLen .a4r repsE4_14_9_40_b1 = 12 := rfl
private theorem e4_14_9_ok_1 : allFixedOk 4 14 repsE4_14_9_40_b1 = true := rfl
theorem e4_14_9_eq : listWordEq codeE4_14_9_40 (expandOrbits .a4r repsE4_14_9_40) = true :=
  (eq_expandOrbits_append e4_14_9_eq_0 e4_14_9_eq_1)
theorem e4_14_9_len : orbitsTotalLen .a4r repsE4_14_9_40 = 40 :=
  (orbitsTotalLen_combine (m1 := 28) (m2 := 12) e4_14_9_len_0 e4_14_9_len_1)
theorem e4_14_9_ok : allFixedOk 4 14 repsE4_14_9_40 = true :=
  (allFixedOk_append e4_14_9_ok_0 e4_14_9_ok_1)
theorem e4_14_9_far : allOrbitsFar .a4r 9 repsE4_14_9_40 = true := rfl
