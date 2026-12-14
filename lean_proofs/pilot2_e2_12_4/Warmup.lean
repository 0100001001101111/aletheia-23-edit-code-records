import Spec

/-!
Warmup calibration & exact alignment characterization theorem (`AlignmentEquivProp`),
proved purely in core Lean 4.36.0 (`Init` only, 0 axioms).
-/

open AletheiaSpec

theorem impostor_control : AletheiaSpec.ImpostorControlProp := by
  constructor
  · rfl
  · refine EditLe.step (EditStep.del [] [true, false, true] false) ?_
    refine EditLe.step (EditStep.ins [true, false, true] [] false) ?_
    exact EditLe.refl 0 [true, false, true, false]

private inductive Sub1 : List Bool → List Bool → Prop where
  | here (a b : Bool) (xs : List Bool) : Sub1 (a :: xs) (b :: xs)
  | skip (x : Bool) {xs ys : List Bool} : Sub1 xs ys → Sub1 (x :: xs) (x :: ys)

private inductive Del1 : List Bool → List Bool → Prop where
  | here (a : Bool) (xs : List Bool) : Del1 (a :: xs) xs
  | skip (x : Bool) {xs ys : List Bool} : Del1 xs ys → Del1 (x :: xs) (x :: ys)

private theorem sub1_of_append :
    ∀ (pre suf : List Bool) (a b : Bool), Sub1 (pre ++ a :: suf) (pre ++ b :: suf)
  | [], suf, a, b => Sub1.here a b suf
  | x :: ps, suf, a, b => Sub1.skip x (sub1_of_append ps suf a b)

private theorem del1_of_append :
    ∀ (pre suf : List Bool) (a : Bool), Del1 (pre ++ a :: suf) (pre ++ suf)
  | [], suf, a => Del1.here a suf
  | x :: ps, suf, a => Del1.skip x (del1_of_append ps suf a)

private theorem editStep_cons (x : Bool) {u v : List Bool} (h : EditStep u v) :
    EditStep (x :: u) (x :: v) := by
  cases h with
  | sub pre suf a b => exact EditStep.sub (x :: pre) suf a b
  | del pre suf a => exact EditStep.del (x :: pre) suf a
  | ins pre suf a => exact EditStep.ins (x :: pre) suf a

private theorem editLe_cons (x : Bool) {k : Nat} {u v : List Bool} (h : EditLe k u v) :
    EditLe k (x :: u) (x :: v) := by
  induction h with
  | refl k u => exact EditLe.refl k (x :: u)
  | step hs _ ih => exact EditLe.step (editStep_cons x hs) ih

private theorem editLe_mono {k1 k2 : Nat} (hk : k1 ≤ k2) {u v : List Bool} (h : EditLe k1 u v) :
    EditLe k2 u v := by
  induction h generalizing k2 with
  | refl _ u => exact EditLe.refl k2 u
  | step hs _ ih =>
    cases k2 with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
    | succ m => exact EditLe.step hs (ih (Nat.le_of_succ_le_succ hk))

private theorem editLe_trans {k1 k2 : Nat} {u w v : List Bool}
    (h1 : EditLe k1 u w) (h2 : EditLe k2 w v) : EditLe (k1 + k2) u v := by
  induction h1 with
  | refl m x => exact editLe_mono (Nat.le_add_left k2 m) h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact EditLe.step hs (ih h2)

private theorem del1_to_step {u v : List Bool} (h : Del1 u v) : EditStep u v := by
  induction h with
  | here a xs => exact EditStep.del [] xs a
  | skip x _ ih => exact editStep_cons x ih

private theorem del1_to_ins_step {u v : List Bool} (h : Del1 u v) : EditStep v u := by
  induction h with
  | here a xs => exact EditStep.ins [] xs a
  | skip x _ ih => exact editStep_cons x ih

private theorem editStep_classify {u v : List Bool} (h : EditStep u v) :
    Sub1 u v ∨ Del1 u v ∨ Del1 v u := by
  cases h with
  | sub pre suf a b => exact Or.inl (sub1_of_append pre suf a b)
  | del pre suf a => exact Or.inr (Or.inl (del1_of_append pre suf a))
  | ins pre suf a => exact Or.inr (Or.inr (del1_of_append pre suf a))

private theorem sub1_len {u v : List Bool} (h : Sub1 u v) : u.length = v.length := by
  induction h with
  | here _ _ _ => rfl
  | skip _ _ ih => exact congrArg Nat.succ ih

private theorem del1_len {u v : List Bool} (h : Del1 u v) : u.length = v.length + 1 := by
  induction h with
  | here _ _ => rfl
  | skip _ _ ih => exact congrArg Nat.succ ih

private theorem sub1_symm {u v : List Bool} (h : Sub1 u v) : Sub1 v u := by
  induction h with
  | here a b xs => exact Sub1.here b a xs
  | skip x _ ih => exact Sub1.skip x ih

private theorem del1_diamond {w u v : List Bool} (hu : Del1 w u) (hv : Del1 w v) :
    u = v ∨ ∃ t, Del1 u t ∧ Del1 v t := by
  induction hu generalizing v with
  | here a xs =>
    cases hv with
    | here _ _ => exact Or.inl rfl
    | skip _ h2 => exact Or.inr ⟨_, h2, Del1.here a _⟩
  | skip x h1 ih =>
    cases hv with
    | here _ _ => exact Or.inr ⟨_, Del1.here x _, h1⟩
    | skip _ h2 =>
      cases ih h2 with
      | inl eq => exact Or.inl (congrArg (x :: ·) eq)
      | inr hex =>
        rcases hex with ⟨t, ht1, ht2⟩
        exact Or.inr ⟨x :: t, Del1.skip x ht1, Del1.skip x ht2⟩

private theorem sub1_del1_comm {u w v : List Bool} (hs : Sub1 u w) (hd : Del1 w v) :
    Del1 u v ∨ ∃ t, Del1 u t ∧ Sub1 t v := by
  induction hs generalizing v with
  | here a b xs =>
    cases hd with
    | here _ _ => exact Or.inl (Del1.here a xs)
    | skip _ hd2 => exact Or.inr ⟨_, Del1.skip a hd2, Sub1.here a b _⟩
  | skip x hs1 ih =>
    cases hd with
    | here _ _ => exact Or.inr ⟨_, Del1.here x _, hs1⟩
    | skip _ hd2 =>
      cases ih hd2 with
      | inl hd' => exact Or.inl (Del1.skip x hd')
      | inr hex =>
        rcases hex with ⟨t, ht1, ht2⟩
        exact Or.inr ⟨x :: t, Del1.skip x ht1, Sub1.skip x ht2⟩

private theorem del1_sub1_comm {w u v : List Bool} (hd : Del1 w u) (hs : Sub1 w v) :
    Del1 v u ∨ ∃ t, Del1 v t ∧ Sub1 t u :=
  sub1_del1_comm (sub1_symm hs) hd

private theorem bool_beq_refl : ∀ (a : Bool), (a == a) = true
  | false => rfl
  | true => rfl

private theorem hammingLe_refl (k : Nat) : ∀ (u : List Bool), hammingLe k u u = true
  | [] => rfl
  | a :: xs => by
    show (if (a == a) then hammingLe k xs xs else match k with | 0 => false | k' + 1 => hammingLe k' xs xs) = true
    rw [bool_beq_refl a]
    exact hammingLe_refl k xs

private theorem hammingLe_mono {u v : List Bool} {k1 k2 : Nat}
    (hk : k1 ≤ k2) (h : hammingLe k1 u v = true) : hammingLe k2 u v = true := by
  induction u generalizing v k1 k2 with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => exact h
  | cons a xs ih =>
    cases v with
    | nil => exact h
    | cons b ys =>
      cases a <;> cases b
      · exact ih hk h
      · cases k1 with
        | zero => exact Bool.noConfusion h
        | succ m1 =>
          cases k2 with
          | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
          | succ m2 => exact ih (Nat.le_of_succ_le_succ hk) h
      · cases k1 with
        | zero => exact Bool.noConfusion h
        | succ m1 =>
          cases k2 with
          | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
          | succ m2 => exact ih (Nat.le_of_succ_le_succ hk) h
      · exact ih hk h

private theorem hammingLe_of_sub1 {k : Nat} {u w v : List Bool}
    (hs : Sub1 u w) (h : hammingLe k w v = true) : hammingLe (k + 1) u v = true := by
  induction hs generalizing k v with
  | here a b xs =>
    cases v with
    | nil => exact Bool.noConfusion h
    | cons c ys =>
      cases a <;> cases b <;> cases c
      · exact hammingLe_mono (Nat.le_succ k) h
      · exact hammingLe_mono (Nat.le_succ k) h
      · cases k with
        | zero => exact Bool.noConfusion h
        | succ m => exact hammingLe_mono (Nat.le_succ (m + 1)) (hammingLe_mono (Nat.le_succ m) h)
      · exact h
      · exact h
      · cases k with
        | zero => exact Bool.noConfusion h
        | succ m => exact hammingLe_mono (Nat.le_succ (m + 1)) (hammingLe_mono (Nat.le_succ m) h)
      · exact hammingLe_mono (Nat.le_succ k) h
      · exact hammingLe_mono (Nat.le_succ k) h
  | skip x hs1 ih =>
    cases v with
    | nil => exact Bool.noConfusion h
    | cons c ys =>
      cases x <;> cases c
      · exact ih h
      · cases k with
        | zero => exact Bool.noConfusion h
        | succ m => exact ih h
      · cases k with
        | zero => exact Bool.noConfusion h
        | succ m => exact ih h
      · exact ih h

private theorem mem_map_cons (x : Bool) {t : List Bool} :
    ∀ {ls : List (List Bool)}, t ∈ ls → (x :: t) ∈ ls.map (x :: ·)
  | [], h => nomatch h
  | _ :: _, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_cons x h')

private theorem mem_of_mem_map_cons (x : Bool) {w : List Bool} :
    ∀ {ls : List (List Bool)}, w ∈ ls.map (x :: ·) → ∃ t, t ∈ ls ∧ w = x :: t
  | [], h => nomatch h
  | y :: _, h => by
    cases h with
    | head _ => exact ⟨y, List.Mem.head _, rfl⟩
    | tail _ h' =>
      rcases mem_of_mem_map_cons x h' with ⟨t, ht, eq⟩
      exact ⟨t, List.Mem.tail _ ht, eq⟩

private theorem mem_delsOf_of_del1 {u w : List Bool} (h : Del1 u w) : w ∈ delsOf u := by
  induction h with
  | here _ _ => exact List.Mem.head _
  | skip x _ ih => exact List.Mem.tail _ (mem_map_cons x ih)

private theorem del1_of_mem_delsOf : ∀ {u w : List Bool}, w ∈ delsOf u → Del1 u w
  | [], _, h => nomatch h
  | x :: xs, _, h => by
    cases h with
    | head _ => exact Del1.here x xs
    | tail _ h' =>
      rcases mem_of_mem_map_cons x h' with ⟨t, ht, eq⟩
      rw [eq]
      exact Del1.skip x (del1_of_mem_delsOf ht)

private theorem list_any_true_of_mem {α : Type} {p : α → Bool} {x : α} {l : List α}
    (hm : x ∈ l) (hp : p x = true) : l.any p = true := by
  induction hm with
  | head ys =>
    change (p x || ys.any p) = true
    rw [hp]
    rfl
  | tail y hm' ih =>
    change (p y || List.any _ p) = true
    rw [ih]
    cases p y <;> rfl

private theorem exists_mem_of_list_any_true {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.any p = true → ∃ x, x ∈ l ∧ p x = true
  | [], h => Bool.noConfusion h
  | y :: ys, h => by
    change (p y || ys.any p) = true at h
    cases hpy : p y with
    | true => exact ⟨y, List.Mem.head _, hpy⟩
    | false =>
      rw [hpy] at h
      rcases exists_mem_of_list_any_true h with ⟨x, hx, hpx⟩
      exact ⟨x, List.Mem.tail _ hx, hpx⟩

private theorem fastClose3_of_hammingLe3 {u v : List Bool} (h : hammingLe 3 u v = true) :
    fastClose3 u v = true := by
  unfold fastClose3
  rw [h]
  rfl

private theorem fastClose3_of_del_align {u v du dv : List Bool}
    (hu : Del1 u du) (hv : Del1 v dv) (hh : hammingLe 1 du dv = true) :
    fastClose3 u v = true := by
  unfold fastClose3
  have hinner : (delsOf v).any (fun x => hammingLe 1 du x) = true :=
    list_any_true_of_mem (mem_delsOf_of_del1 hv) hh
  have houter : (delsOf u).any (fun x => (delsOf v).any (fun y => hammingLe 1 x y)) = true :=
    list_any_true_of_mem (mem_delsOf_of_del1 hu) hinner
  rw [houter]
  cases hammingLe 3 u v <;> rfl

private theorem fastClose3_of_eq {u v : List Bool} (h : u = v) : fastClose3 u v = true := by
  subst h
  exact fastClose3_of_hammingLe3 (hammingLe_refl 3 u)

private theorem fastClose3_of_del_sub_ins {u v du dv : List Bool}
    (hu : Del1 u du) (hs : Sub1 du dv) (hv : Del1 v dv) : fastClose3 u v = true :=
  fastClose3_of_del_align hu hv (hammingLe_of_sub1 hs (hammingLe_refl 0 dv))

private theorem fastClose3_of_del_eq {u v d : List Bool}
    (hu : Del1 u d) (hv : Del1 v d) : fastClose3 u v = true :=
  fastClose3_of_del_align hu hv (hammingLe_refl 1 d)

private theorem fastClose3_of_ins_del {u w v : List Bool}
    (hi : Del1 w u) (hd : Del1 w v) : fastClose3 u v = true := by
  cases del1_diamond hi hd with
  | inl eq => exact fastClose3_of_eq eq
  | inr hex =>
    rcases hex with ⟨t, ht1, ht2⟩
    exact fastClose3_of_del_eq ht1 ht2

private theorem fastClose3_of_ins_del_sub {u w1 w2 v : List Bool}
    (h1 : Del1 w1 u) (h2 : Del1 w1 w2) (h3 : Sub1 w2 v) : fastClose3 u v = true := by
  cases del1_diamond h1 h2 with
  | inl eq =>
    subst eq
    exact fastClose3_of_hammingLe3 (hammingLe_mono (Nat.le_succ 2) (hammingLe_mono (Nat.le_succ 1) (hammingLe_of_sub1 h3 (hammingLe_refl 0 v))))
  | inr hex =>
    rcases hex with ⟨t, htu, htw2⟩
    cases del1_sub1_comm htw2 h3 with
    | inl hvt => exact fastClose3_of_del_eq htu hvt
    | inr hex2 =>
      rcases hex2 with ⟨s, hvs, hst⟩
      exact fastClose3_of_del_sub_ins htu (sub1_symm hst) hvs

private theorem fastClose3_of_sub_ins_del {u w1 w2 v : List Bool}
    (h1 : Sub1 u w1) (h2 : Del1 w2 w1) (h3 : Del1 w2 v) : fastClose3 u v = true := by
  cases del1_diamond h2 h3 with
  | inl eq =>
    subst eq
    exact fastClose3_of_hammingLe3 (hammingLe_mono (Nat.le_succ 2) (hammingLe_mono (Nat.le_succ 1) (hammingLe_of_sub1 h1 (hammingLe_refl 0 w1))))
  | inr hex =>
    rcases hex with ⟨t, htw1, htv⟩
    cases sub1_del1_comm h1 htw1 with
    | inl hut => exact fastClose3_of_del_eq hut htv
    | inr hex2 =>
      rcases hex2 with ⟨s, hus, hst⟩
      exact fastClose3_of_del_sub_ins hus hst htv

private theorem fastClose3_of_ins_sub_del {u w1 w2 v : List Bool}
    (h1 : Del1 w1 u) (h2 : Sub1 w1 w2) (h3 : Del1 w2 v) : fastClose3 u v = true := by
  cases del1_sub1_comm h1 h2 with
  | inl hw2u => exact fastClose3_of_ins_del hw2u h3
  | inr hex =>
    rcases hex with ⟨t, hw2t, htu⟩
    cases del1_diamond hw2t h3 with
    | inl eq =>
      subst eq
      exact fastClose3_of_hammingLe3 (hammingLe_mono (Nat.le_succ 2) (hammingLe_mono (Nat.le_succ 1) (hammingLe_of_sub1 (sub1_symm htu) (hammingLe_refl 0 t))))
    | inr hex2 =>
      rcases hex2 with ⟨s, hts, hvs⟩
      cases sub1_del1_comm (sub1_symm htu) hts with
      | inl hus => exact fastClose3_of_del_eq hus hvs
      | inr hex3 =>
        rcases hex3 with ⟨r, hur, hrs⟩
        exact fastClose3_of_del_sub_ins hur hrs hvs

private theorem nat_ne_add1 (n : Nat) : n ≠ n + 1 :=
  Nat.ne_of_lt (Nat.lt_succ_self n)

private theorem nat_ne_add2 (n : Nat) : n ≠ n + 2 :=
  Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self n))

private theorem nat_ne_add3 (n : Nat) : n ≠ n + 3 :=
  Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self n)))

private theorem editLe0_eq {u v : List Bool} (h : EditLe 0 u v) : u = v := by
  generalize hk : 0 = k at h
  cases h with
  | refl _ _ => rfl
  | step _ _ => exact Nat.noConfusion hk

private theorem editLe_succ_cases {k : Nat} {u v : List Bool} (h : EditLe (k + 1) u v) :
    u = v ∨ ∃ w, EditStep u w ∧ EditLe k w v := by
  generalize hm : k + 1 = m at h
  cases h with
  | refl _ _ => exact Or.inl rfl
  | step hs hrest =>
    cases Nat.succ.inj hm
    exact Or.inr ⟨_, hs, hrest⟩

private theorem fastClose3_of_editLe2 {u v : List Bool} (h : EditLe 2 u v) (hlen : u.length = v.length) :
    fastClose3 u v = true := by
  rcases editLe_succ_cases h with rfl | ⟨w1, hs1, hrest1⟩
  · exact fastClose3_of_eq rfl
  · rcases editLe_succ_cases hrest1 with heq1 | ⟨w2, hs2, hrest2⟩
    · rw [heq1] at hs1
      rcases editStep_classify hs1 with h1 | h1 | h1
      · exact fastClose3_of_hammingLe3 (hammingLe_mono (Nat.le_succ 2) (hammingLe_mono (Nat.le_succ 1) (hammingLe_of_sub1 h1 (hammingLe_refl 0 v))))
      · exact False.elim (nat_ne_add1 v.length (hlen.symm.trans (del1_len h1)))
      · exact False.elim (nat_ne_add1 u.length (hlen.trans (del1_len h1)))
    · cases editLe0_eq hrest2
      rcases editStep_classify hs1 with h1 | h1 | h1 <;>
      rcases editStep_classify hs2 with h2 | h2 | h2
      · exact fastClose3_of_hammingLe3 (hammingLe_mono (Nat.le_succ 2) (hammingLe_of_sub1 h1 (hammingLe_of_sub1 h2 (hammingLe_refl 0 v))))
      · exact False.elim (nat_ne_add1 v.length (hlen.symm.trans ((sub1_len h1).trans (del1_len h2))))
      · exact False.elim (nat_ne_add1 u.length (hlen.trans ((del1_len h2).trans (congrArg Nat.succ (sub1_len h1).symm))))
      · exact False.elim (nat_ne_add1 v.length (hlen.symm.trans ((del1_len h1).trans (congrArg Nat.succ (sub1_len h2)))))
      · exact False.elim (nat_ne_add2 v.length (hlen.symm.trans ((del1_len h1).trans (congrArg Nat.succ (del1_len h2)))))
      · exact fastClose3_of_del_eq h1 h2
      · exact False.elim (nat_ne_add1 u.length (hlen.trans ((sub1_len h2).symm.trans (del1_len h1))))
      · exact fastClose3_of_ins_del h1 h2
      · exact False.elim (nat_ne_add2 u.length (hlen.trans ((del1_len h2).trans (congrArg Nat.succ (del1_len h1)))))

private theorem fastClose3_of_editLe3 {u v : List Bool} (h : EditLe 3 u v) (hlen : u.length = v.length) :
    fastClose3 u v = true := by
  rcases editLe_succ_cases h with rfl | ⟨w1, hs1, hrest1⟩
  · exact fastClose3_of_eq rfl
  · rcases editLe_succ_cases hrest1 with rfl | ⟨w2, hs2, hrest2⟩
    · exact fastClose3_of_editLe2 (EditLe.step hs1 (EditLe.refl 1 _)) hlen
    · rcases editLe_succ_cases hrest2 with rfl | ⟨w3, hs3, hrest3⟩
      · exact fastClose3_of_editLe2 (EditLe.step hs1 (EditLe.step hs2 (EditLe.refl 0 _))) hlen
      · cases editLe0_eq hrest3
        rcases editStep_classify hs1 with h1 | h1 | h1 <;>
        rcases editStep_classify hs2 with h2 | h2 | h2 <;>
        rcases editStep_classify hs3 with h3 | h3 | h3
        -- 1. sub, sub, sub
        · exact fastClose3_of_hammingLe3
            (hammingLe_of_sub1 h1 (hammingLe_of_sub1 h2 (hammingLe_of_sub1 h3 (hammingLe_refl 0 v))))
        -- 2. sub, sub, del
        · exact False.elim (nat_ne_add1 v.length (hlen.symm.trans ((sub1_len h1).trans ((sub1_len h2).trans (del1_len h3)))))
        -- 3. sub, sub, ins
        · exact False.elim (nat_ne_add1 u.length (hlen.trans ((del1_len h3).trans (congrArg Nat.succ ((sub1_len h2).symm.trans (sub1_len h1).symm)))))
        -- 4. sub, del, sub
        · exact False.elim (nat_ne_add1 v.length (hlen.symm.trans ((sub1_len h1).trans ((del1_len h2).trans (congrArg Nat.succ (sub1_len h3))))))
        -- 5. sub, del, del
        · exact False.elim (nat_ne_add2 v.length (hlen.symm.trans ((sub1_len h1).trans ((del1_len h2).trans (congrArg Nat.succ (del1_len h3))))))
        -- 6. sub, del, ins
        · cases sub1_del1_comm h1 h2 with
          | inl hud => exact fastClose3_of_del_eq hud h3
          | inr hex =>
            rcases hex with ⟨t, hut, htw⟩
            exact fastClose3_of_del_sub_ins hut htw h3
        -- 7. sub, ins, sub
        · exact False.elim (nat_ne_add1 u.length (hlen.trans ((sub1_len h3).symm.trans ((del1_len h2).trans (congrArg Nat.succ (sub1_len h1).symm)))))
        -- 8. sub, ins, del
        · exact fastClose3_of_sub_ins_del h1 h2 h3
        -- 9. sub, ins, ins
        · exact False.elim (nat_ne_add2 u.length (hlen.trans ((del1_len h3).trans (congrArg Nat.succ ((del1_len h2).trans (congrArg Nat.succ (sub1_len h1).symm))))))
        -- 10. del, sub, sub
        · exact False.elim (nat_ne_add1 v.length (hlen.symm.trans ((del1_len h1).trans (congrArg Nat.succ ((sub1_len h2).trans (sub1_len h3))))))
        -- 11. del, sub, del
        · exact False.elim (nat_ne_add2 v.length (hlen.symm.trans ((del1_len h1).trans (congrArg Nat.succ ((sub1_len h2).trans (del1_len h3))))))
        -- 12. del, sub, ins
        · exact fastClose3_of_del_sub_ins h1 h2 h3
        -- 13. del, del, sub
        · exact False.elim (nat_ne_add2 v.length (hlen.symm.trans ((del1_len h1).trans (congrArg Nat.succ ((del1_len h2).trans (congrArg Nat.succ (sub1_len h3)))))))
        -- 14. del, del, del
        · exact False.elim (nat_ne_add3 v.length (hlen.symm.trans ((del1_len h1).trans (congrArg Nat.succ ((del1_len h2).trans (congrArg Nat.succ (del1_len h3)))))))
        -- 15. del, del, ins
        · have eq1 : u.length = v.length + 1 := by
            have l1 := del1_len h1; have l2 := del1_len h2; have l3 := del1_len h3
            rw [l2, ← l3] at l1; exact l1
          exact False.elim (nat_ne_add1 v.length (hlen.symm.trans eq1))
        -- 16. del, ins, sub
        · cases del1_sub1_comm h2 h3 with
          | inl hvw => exact fastClose3_of_del_eq h1 hvw
          | inr hex =>
            rcases hex with ⟨t, hvt, htw⟩
            exact fastClose3_of_del_sub_ins h1 (sub1_symm htw) hvt
        -- 17. del, ins, del
        · have l1 := del1_len h1; have l2 := del1_len h2; have l3 := del1_len h3
          have eqw := Nat.succ.inj (l2.symm.trans l3)
          exact False.elim (nat_ne_add1 v.length (hlen.symm.trans (l1.trans (congrArg Nat.succ eqw))))
        -- 18. del, ins, ins
        · have l1 := del1_len h1; have l2 := del1_len h2; have l3 := del1_len h3
          have eqw := l1.trans l2.symm
          exact False.elim (nat_ne_add1 u.length (hlen.trans (l3.trans (congrArg Nat.succ eqw.symm))))
        -- 19. ins, sub, sub
        · exact False.elim (nat_ne_add1 u.length (hlen.trans (((sub1_len h2).trans (sub1_len h3)).symm.trans (del1_len h1))))
        -- 20. ins, sub, del
        · exact fastClose3_of_ins_sub_del h1 h2 h3
        -- 21. ins, sub, ins
        · exact False.elim (nat_ne_add2 u.length (hlen.trans ((del1_len h3).trans (congrArg Nat.succ ((sub1_len h2).symm.trans (del1_len h1))))))
        -- 22. ins, del, sub
        · exact fastClose3_of_ins_del_sub h1 h2 h3
        -- 23. ins, del, del
        · have l1 := del1_len h1; have l2 := del1_len h2; have l3 := del1_len h3
          have eqw := Nat.succ.inj (l1.symm.trans l2)
          exact False.elim (nat_ne_add1 v.length (hlen.symm.trans (eqw.trans l3)))
        -- 24. ins, del, ins
        · have l1 := del1_len h1; have l2 := del1_len h2; have l3 := del1_len h3
          have eqw := Nat.succ.inj (l1.symm.trans l2)
          exact False.elim (nat_ne_add1 u.length (hlen.trans (l3.trans (congrArg Nat.succ eqw.symm))))
        -- 25. ins, ins, sub
        · exact False.elim (nat_ne_add2 u.length (hlen.trans ((sub1_len h3).symm.trans ((del1_len h2).trans (congrArg Nat.succ (del1_len h1))))))
        -- 26. ins, ins, del
        · have l1 := del1_len h1; have l2 := del1_len h2; have l3 := del1_len h3
          have eqw := Nat.succ.inj (l3.symm.trans l2)
          exact False.elim (nat_ne_add1 u.length (hlen.trans (eqw.trans l1)))
        -- 27. ins, ins, ins
        · exact False.elim (nat_ne_add3 u.length (hlen.trans ((del1_len h3).trans (congrArg Nat.succ ((del1_len h2).trans (congrArg Nat.succ (del1_len h1)))))))

private theorem editLe_of_hammingLe :
    ∀ {u v : List Bool} {k : Nat}, hammingLe k u v = true → EditLe k u v
  | [], [], k, _ => EditLe.refl k []
  | [], _ :: _, _, h => Bool.noConfusion h
  | _ :: _, [], _, h => Bool.noConfusion h
  | a :: xs, b :: ys, k, h => by
    cases a <;> cases b
    · exact editLe_cons false (editLe_of_hammingLe h)
    · cases k with
      | zero => exact Bool.noConfusion h
      | succ m =>
        exact EditLe.step (EditStep.sub [] xs false true)
          (editLe_cons true (editLe_of_hammingLe h))
    · cases k with
      | zero => exact Bool.noConfusion h
      | succ m =>
        exact EditLe.step (EditStep.sub [] xs true false)
          (editLe_cons false (editLe_of_hammingLe h))
    · exact editLe_cons true (editLe_of_hammingLe h)

private theorem editLe3_of_fastClose3 {u v : List Bool} (h : fastClose3 u v = true) :
    EditLe 3 u v := by
  unfold fastClose3 at h
  cases hh : hammingLe 3 u v with
  | true => exact editLe_of_hammingLe hh
  | false =>
    rw [hh] at h
    rcases exists_mem_of_list_any_true h with ⟨du, hdu, hinner⟩
    rcases exists_mem_of_list_any_true hinner with ⟨dv, hdv, h1⟩
    have s1 : EditStep u du := del1_to_step (del1_of_mem_delsOf hdu)
    have s2 : EditLe 1 du dv := editLe_of_hammingLe h1
    have s3 : EditLe 1 dv v := EditLe.step (del1_to_ins_step (del1_of_mem_delsOf hdv)) (EditLe.refl 0 v)
    exact EditLe.step s1 (editLe_trans s2 s3)

theorem alignment_equiv : AletheiaSpec.AlignmentEquivProp := by
  intro u v hlen
  exact Iff.intro (fun h => fastClose3_of_editLe3 h hlen) (fun h => editLe3_of_fastClose3 h)
