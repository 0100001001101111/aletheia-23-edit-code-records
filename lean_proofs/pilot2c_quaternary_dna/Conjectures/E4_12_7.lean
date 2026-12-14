import Conjectures.E4_13_8

open AletheiaSpec Pilot2CCore Pilot2COrbitMeta Pilot2CReps

private theorem e4_12_7_eq_0 : listWordEq codeE4_12_7_88_b0 (expandOrbits .a4r repsE4_12_7_88_b0) = true := rfl
private theorem e4_12_7_len_0 : orbitsTotalLen .a4r repsE4_12_7_88_b0 = 28 := rfl
private theorem e4_12_7_ok_0 : allFixedOk 4 12 repsE4_12_7_88_b0 = true := rfl
private theorem e4_12_7_eq_1 : listWordEq codeE4_12_7_88_b1 (expandOrbits .a4r repsE4_12_7_88_b1) = true := rfl
private theorem e4_12_7_len_1 : orbitsTotalLen .a4r repsE4_12_7_88_b1 = 24 := rfl
private theorem e4_12_7_ok_1 : allFixedOk 4 12 repsE4_12_7_88_b1 = true := rfl
private theorem e4_12_7_eq_2 : listWordEq codeE4_12_7_88_b2 (expandOrbits .a4r repsE4_12_7_88_b2) = true := rfl
private theorem e4_12_7_len_2 : orbitsTotalLen .a4r repsE4_12_7_88_b2 = 24 := rfl
private theorem e4_12_7_ok_2 : allFixedOk 4 12 repsE4_12_7_88_b2 = true := rfl
private theorem e4_12_7_eq_3 : listWordEq codeE4_12_7_88_b3 (expandOrbits .a4r repsE4_12_7_88_b3) = true := rfl
private theorem e4_12_7_len_3 : orbitsTotalLen .a4r repsE4_12_7_88_b3 = 12 := rfl
private theorem e4_12_7_ok_3 : allFixedOk 4 12 repsE4_12_7_88_b3 = true := rfl
theorem e4_12_7_eq : listWordEq codeE4_12_7_88 (expandOrbits .a4r repsE4_12_7_88) = true :=
  (eq_expandOrbits_append (eq_expandOrbits_append e4_12_7_eq_0 e4_12_7_eq_1) (eq_expandOrbits_append e4_12_7_eq_2 e4_12_7_eq_3))
theorem e4_12_7_len : orbitsTotalLen .a4r repsE4_12_7_88 = 88 :=
  (orbitsTotalLen_combine (m1 := 52) (m2 := 36) (orbitsTotalLen_combine (m1 := 28) (m2 := 24) e4_12_7_len_0 e4_12_7_len_1) (orbitsTotalLen_combine (m1 := 24) (m2 := 12) e4_12_7_len_2 e4_12_7_len_3))
theorem e4_12_7_ok : allFixedOk 4 12 repsE4_12_7_88 = true :=
  (allFixedOk_append (allFixedOk_append e4_12_7_ok_0 e4_12_7_ok_1) (allFixedOk_append e4_12_7_ok_2 e4_12_7_ok_3))
theorem e4_12_7_far : allOrbitsFar .a4r 7 repsE4_12_7_88 = true := rfl
