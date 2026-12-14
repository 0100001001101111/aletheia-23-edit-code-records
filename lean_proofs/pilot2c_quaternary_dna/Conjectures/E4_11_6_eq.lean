import Conjectures.E4_9_5_1

open AletheiaSpec Pilot2CCore Pilot2COrbitMeta Pilot2CReps

private theorem e4_11_6_eq_0 : listWordEq codeE4_11_6_148_b0 (expandOrbits .s4t repsE4_11_6_148_b0) = true := rfl
private theorem e4_11_6_len_0 : orbitsTotalLen .s4t repsE4_11_6_148_b0 = 16 := rfl
private theorem e4_11_6_ok_0 : allFixedOk 4 11 repsE4_11_6_148_b0 = true := rfl
private theorem e4_11_6_eq_1 : listWordEq codeE4_11_6_148_b1 (expandOrbits .s4t repsE4_11_6_148_b1) = true := rfl
private theorem e4_11_6_len_1 : orbitsTotalLen .s4t repsE4_11_6_148_b1 = 24 := rfl
private theorem e4_11_6_ok_1 : allFixedOk 4 11 repsE4_11_6_148_b1 = true := rfl
private theorem e4_11_6_eq_2 : listWordEq codeE4_11_6_148_b2 (expandOrbits .s4t repsE4_11_6_148_b2) = true := rfl
private theorem e4_11_6_len_2 : orbitsTotalLen .s4t repsE4_11_6_148_b2 = 24 := rfl
private theorem e4_11_6_ok_2 : allFixedOk 4 11 repsE4_11_6_148_b2 = true := rfl
private theorem e4_11_6_eq_3 : listWordEq codeE4_11_6_148_b3 (expandOrbits .s4t repsE4_11_6_148_b3) = true := rfl
private theorem e4_11_6_len_3 : orbitsTotalLen .s4t repsE4_11_6_148_b3 = 12 := rfl
private theorem e4_11_6_ok_3 : allFixedOk 4 11 repsE4_11_6_148_b3 = true := rfl
private theorem e4_11_6_eq_4 : listWordEq codeE4_11_6_148_b4 (expandOrbits .s4t repsE4_11_6_148_b4) = true := rfl
private theorem e4_11_6_len_4 : orbitsTotalLen .s4t repsE4_11_6_148_b4 = 24 := rfl
private theorem e4_11_6_ok_4 : allFixedOk 4 11 repsE4_11_6_148_b4 = true := rfl
private theorem e4_11_6_eq_5 : listWordEq codeE4_11_6_148_b5 (expandOrbits .s4t repsE4_11_6_148_b5) = true := rfl
private theorem e4_11_6_len_5 : orbitsTotalLen .s4t repsE4_11_6_148_b5 = 12 := rfl
private theorem e4_11_6_ok_5 : allFixedOk 4 11 repsE4_11_6_148_b5 = true := rfl
private theorem e4_11_6_eq_6 : listWordEq codeE4_11_6_148_b6 (expandOrbits .s4t repsE4_11_6_148_b6) = true := rfl
private theorem e4_11_6_len_6 : orbitsTotalLen .s4t repsE4_11_6_148_b6 = 24 := rfl
private theorem e4_11_6_ok_6 : allFixedOk 4 11 repsE4_11_6_148_b6 = true := rfl
private theorem e4_11_6_eq_7 : listWordEq codeE4_11_6_148_b7 (expandOrbits .s4t repsE4_11_6_148_b7) = true := rfl
private theorem e4_11_6_len_7 : orbitsTotalLen .s4t repsE4_11_6_148_b7 = 12 := rfl
private theorem e4_11_6_ok_7 : allFixedOk 4 11 repsE4_11_6_148_b7 = true := rfl
theorem e4_11_6_eq : listWordEq codeE4_11_6_148 (expandOrbits .s4t repsE4_11_6_148) = true :=
  (eq_expandOrbits_append (eq_expandOrbits_append (eq_expandOrbits_append e4_11_6_eq_0 e4_11_6_eq_1) (eq_expandOrbits_append e4_11_6_eq_2 e4_11_6_eq_3)) (eq_expandOrbits_append (eq_expandOrbits_append e4_11_6_eq_4 e4_11_6_eq_5) (eq_expandOrbits_append e4_11_6_eq_6 e4_11_6_eq_7)))
theorem e4_11_6_len : orbitsTotalLen .s4t repsE4_11_6_148 = 148 :=
  (orbitsTotalLen_combine (m1 := 76) (m2 := 72) (orbitsTotalLen_combine (m1 := 40) (m2 := 36) (orbitsTotalLen_combine (m1 := 16) (m2 := 24) e4_11_6_len_0 e4_11_6_len_1) (orbitsTotalLen_combine (m1 := 24) (m2 := 12) e4_11_6_len_2 e4_11_6_len_3)) (orbitsTotalLen_combine (m1 := 36) (m2 := 36) (orbitsTotalLen_combine (m1 := 24) (m2 := 12) e4_11_6_len_4 e4_11_6_len_5) (orbitsTotalLen_combine (m1 := 24) (m2 := 12) e4_11_6_len_6 e4_11_6_len_7)))
theorem e4_11_6_ok : allFixedOk 4 11 repsE4_11_6_148 = true :=
  (allFixedOk_append (allFixedOk_append (allFixedOk_append e4_11_6_ok_0 e4_11_6_ok_1) (allFixedOk_append e4_11_6_ok_2 e4_11_6_ok_3)) (allFixedOk_append (allFixedOk_append e4_11_6_ok_4 e4_11_6_ok_5) (allFixedOk_append e4_11_6_ok_6 e4_11_6_ok_7)))
