import Conjectures.E4_12_7

open AletheiaSpec Pilot2CCore Pilot2COrbitMeta Pilot2CReps

private theorem e4_9_5_eq_0 : listWordEq codeE4_9_5_112_b0 (expandOrbits .a4 repsE4_9_5_112_b0) = true := rfl
private theorem e4_9_5_len_0 : orbitsTotalLen .a4 repsE4_9_5_112_b0 = 28 := rfl
private theorem e4_9_5_ok_0 : allFixedOk 4 9 repsE4_9_5_112_b0 = true := rfl
private theorem e4_9_5_eq_1 : listWordEq codeE4_9_5_112_b1 (expandOrbits .a4 repsE4_9_5_112_b1) = true := rfl
private theorem e4_9_5_len_1 : orbitsTotalLen .a4 repsE4_9_5_112_b1 = 24 := rfl
private theorem e4_9_5_ok_1 : allFixedOk 4 9 repsE4_9_5_112_b1 = true := rfl
private theorem e4_9_5_eq_2 : listWordEq codeE4_9_5_112_b2 (expandOrbits .a4 repsE4_9_5_112_b2) = true := rfl
private theorem e4_9_5_len_2 : orbitsTotalLen .a4 repsE4_9_5_112_b2 = 24 := rfl
private theorem e4_9_5_ok_2 : allFixedOk 4 9 repsE4_9_5_112_b2 = true := rfl
private theorem e4_9_5_eq_3 : listWordEq codeE4_9_5_112_b3 (expandOrbits .a4 repsE4_9_5_112_b3) = true := rfl
private theorem e4_9_5_len_3 : orbitsTotalLen .a4 repsE4_9_5_112_b3 = 24 := rfl
private theorem e4_9_5_ok_3 : allFixedOk 4 9 repsE4_9_5_112_b3 = true := rfl
private theorem e4_9_5_eq_4 : listWordEq codeE4_9_5_112_b4 (expandOrbits .a4 repsE4_9_5_112_b4) = true := rfl
private theorem e4_9_5_len_4 : orbitsTotalLen .a4 repsE4_9_5_112_b4 = 12 := rfl
private theorem e4_9_5_ok_4 : allFixedOk 4 9 repsE4_9_5_112_b4 = true := rfl
theorem e4_9_5_eq : listWordEq codeE4_9_5_112 (expandOrbits .a4 repsE4_9_5_112) = true :=
  (eq_expandOrbits_append (eq_expandOrbits_append e4_9_5_eq_0 e4_9_5_eq_1) (eq_expandOrbits_append e4_9_5_eq_2 (eq_expandOrbits_append e4_9_5_eq_3 e4_9_5_eq_4)))
theorem e4_9_5_len : orbitsTotalLen .a4 repsE4_9_5_112 = 112 :=
  (orbitsTotalLen_combine (m1 := 52) (m2 := 60) (orbitsTotalLen_combine (m1 := 28) (m2 := 24) e4_9_5_len_0 e4_9_5_len_1) (orbitsTotalLen_combine (m1 := 24) (m2 := 36) e4_9_5_len_2 (orbitsTotalLen_combine (m1 := 24) (m2 := 12) e4_9_5_len_3 e4_9_5_len_4)))
theorem e4_9_5_ok : allFixedOk 4 9 repsE4_9_5_112 = true :=
  (allFixedOk_append (allFixedOk_append e4_9_5_ok_0 e4_9_5_ok_1) (allFixedOk_append e4_9_5_ok_2 (allFixedOk_append e4_9_5_ok_3 e4_9_5_ok_4)))
