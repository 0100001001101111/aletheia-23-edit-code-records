import Spec
import Warmup

/-!
Core structurally recursive exact bounded Levenshtein checker (`editLe3`) and
its zero-axiom completeness proof (`editLe3_complete : EditLe 3 u v → editLe3 u v = true`)
via aligned edit derivations (`EditAlign`).
-/

open AletheiaSpec

namespace Pilot2Core

def eqB : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | false :: xs, false :: ys => eqB xs ys
  | true :: xs, true :: ys => eqB xs ys
  | false :: _, true :: _ => false
  | true :: _, false :: _ => false

def editStepLift (prev : List Bool → List Bool → Bool) : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: ys => prev [] ys
  | _ :: xs, [] => prev xs []
  | false :: xs, false :: ys => editStepLift prev xs ys
  | true :: xs, true :: ys => editStepLift prev xs ys
  | false :: xs, true :: ys =>
    match prev xs ys with
    | true => true
    | false =>
      match prev xs (true :: ys) with
      | true => true
      | false => prev (false :: xs) ys
  | true :: xs, false :: ys =>
    match prev xs ys with
    | true => true
    | false =>
      match prev xs (false :: ys) with
      | true => true
      | false => prev (true :: xs) ys

def editLe1 : List Bool → List Bool → Bool := editStepLift eqB
def editLe2 : List Bool → List Bool → Bool := editStepLift editLe1
def editLe3 : List Bool → List Bool → Bool := editStepLift editLe2

def rowFarE (w : List Bool) : List (List Bool) → Bool
  | [] => true
  | v :: vs =>
    match editLe3 w v with
    | true => false
    | false => rowFarE w vs

def allFarE : List (List Bool) → Bool
  | [] => true
  | w :: ws =>
    match rowFarE w ws with
    | false => false
    | true => allFarE ws

def checkBatchE : Nat → List (List Bool) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | m + 1, w :: ws =>
    match rowFarE w ws with
    | false => false
    | true => checkBatchE m ws

private inductive Sub1C : List Bool → List Bool → Prop where
  | here (a b : Bool) (xs : List Bool) : Sub1C (a :: xs) (b :: xs)
  | skip (x : Bool) {xs ys : List Bool} : Sub1C xs ys → Sub1C (x :: xs) (x :: ys)

private inductive Del1C : List Bool → List Bool → Prop where
  | here (a : Bool) (xs : List Bool) : Del1C (a :: xs) xs
  | skip (x : Bool) {xs ys : List Bool} : Del1C xs ys → Del1C (x :: xs) (x :: ys)

private theorem sub1C_of_append :
    ∀ (pre suf : List Bool) (a b : Bool), Sub1C (pre ++ a :: suf) (pre ++ b :: suf)
  | [], suf, a, b => Sub1C.here a b suf
  | x :: ps, suf, a, b => Sub1C.skip x (sub1C_of_append ps suf a b)

private theorem del1C_of_append :
    ∀ (pre suf : List Bool) (a : Bool), Del1C (pre ++ a :: suf) (pre ++ suf)
  | [], suf, a => Del1C.here a suf
  | x :: ps, suf, a => Del1C.skip x (del1C_of_append ps suf a)

private inductive EditAlign : Nat → List Bool → List Bool → Prop where
  | nil (k : Nat) : EditAlign k [] []
  | eq (k : Nat) (a : Bool) {xs ys : List Bool} : EditAlign k xs ys → EditAlign k (a :: xs) (a :: ys)
  | sub {k : Nat} (a b : Bool) {xs ys : List Bool} : EditAlign k xs ys → EditAlign (k + 1) (a :: xs) (b :: ys)
  | del {k : Nat} (a : Bool) {xs ys : List Bool} : EditAlign k xs ys → EditAlign (k + 1) (a :: xs) ys
  | ins {k : Nat} (b : Bool) {xs ys : List Bool} : EditAlign k xs ys → EditAlign (k + 1) xs (b :: ys)

private theorem editAlign_refl (k : Nat) : ∀ (u : List Bool), EditAlign k u u
  | [] => EditAlign.nil k
  | a :: xs => EditAlign.eq k a (editAlign_refl k xs)

private theorem editAlign_symm {k : Nat} {u v : List Bool} (h : EditAlign k u v) : EditAlign k v u := by
  induction h with
  | nil m => exact EditAlign.nil m
  | eq m a _ ih => exact EditAlign.eq m a ih
  | sub a b _ ih => exact EditAlign.sub b a ih
  | del a _ ih => exact EditAlign.ins a ih
  | ins b _ ih => exact EditAlign.del b ih

private theorem editAlign_mono {k1 k2 : Nat} (hk : k1 ≤ k2) {u v : List Bool}
    (h : EditAlign k1 u v) : EditAlign k2 u v := by
  induction h generalizing k2 with
  | nil _ => exact EditAlign.nil k2
  | eq _ a _ ih => exact EditAlign.eq k2 a (ih hk)
  | sub a b _ ih =>
    cases k2 with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
    | succ m => exact EditAlign.sub a b (ih (Nat.le_of_succ_le_succ hk))
  | del a _ ih =>
    cases k2 with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
    | succ m => exact EditAlign.del a (ih (Nat.le_of_succ_le_succ hk))
  | ins b _ ih =>
    cases k2 with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
    | succ m => exact EditAlign.ins b (ih (Nat.le_of_succ_le_succ hk))

private theorem editAlign_of_del1 {k : Nat} {u w v : List Bool}
    (hd : Del1C u w) (h : EditAlign k w v) : EditAlign (k + 1) u v := by
  induction h generalizing u with
  | nil _ =>
    cases hd with
    | here a _ => exact EditAlign.del a (EditAlign.nil _)
  | eq _ a _ ih =>
    cases hd with
    | here c _ => exact EditAlign.del c (EditAlign.eq _ a ‹_›)
    | skip _ hd' => exact EditAlign.eq _ a (ih hd')
  | sub a b _ ih =>
    cases hd with
    | here c _ => exact EditAlign.del c (EditAlign.sub a b ‹_›)
    | skip _ hd' => exact EditAlign.sub a b (ih hd')
  | del a _ ih =>
    cases hd with
    | here c _ => exact EditAlign.del c (EditAlign.del a ‹_›)
    | skip _ hd' => exact EditAlign.del a (ih hd')
  | ins b _ ih =>
    exact EditAlign.ins b (ih hd)

private theorem editAlign_of_sub1 {k : Nat} {u w v : List Bool}
    (hs : Sub1C u w) (h : EditAlign k w v) : EditAlign (k + 1) u v := by
  induction h generalizing u with
  | nil _ => cases hs
  | eq _ b _ ih =>
    cases hs with
    | here a _ _ => exact EditAlign.sub a b ‹_›
    | skip _ hs' => exact EditAlign.eq _ b (ih hs')
  | sub b c _ ih =>
    cases hs with
    | here a _ _ => exact EditAlign.sub a c (editAlign_mono (Nat.le_succ _) ‹_›)
    | skip _ hs' => exact EditAlign.sub b c (ih hs')
  | del b _ ih =>
    cases hs with
    | here a _ _ => exact EditAlign.del a (editAlign_mono (Nat.le_succ _) ‹_›)
    | skip _ hs' => exact EditAlign.del b (ih hs')
  | ins c _ ih =>
    exact EditAlign.ins c (ih hs)

private theorem editAlign_of_ins1 {k : Nat} {u w v : List Bool}
    (hi : Del1C w u) (h : EditAlign k w v) : EditAlign (k + 1) u v := by
  induction h generalizing u with
  | nil _ => cases hi
  | eq _ a _ ih =>
    cases hi with
    | here _ _ => exact EditAlign.ins a ‹_›
    | skip _ hi' => exact EditAlign.eq _ a (ih hi')
  | sub a b _ ih =>
    cases hi with
    | here _ _ => exact EditAlign.ins b (editAlign_mono (Nat.le_succ _) ‹_›)
    | skip _ hi' => exact EditAlign.sub a b (ih hi')
  | del a _ ih =>
    cases hi with
    | here _ _ => exact editAlign_mono (Nat.le_succ _) (editAlign_mono (Nat.le_succ _) ‹_›)
    | skip _ hi' => exact EditAlign.del a (ih hi')
  | ins b _ ih =>
    exact EditAlign.ins b (ih hi)

private theorem editAlign_of_editStep {k : Nat} {u w v : List Bool}
    (hs : EditStep u w) (h : EditAlign k w v) : EditAlign (k + 1) u v := by
  cases hs with
  | sub pre suf a b => exact editAlign_of_sub1 (sub1C_of_append pre suf a b) h
  | del pre suf a => exact editAlign_of_del1 (del1C_of_append pre suf a) h
  | ins pre suf a => exact editAlign_of_ins1 (del1C_of_append pre suf a) h

private theorem editAlign_of_editLe {k : Nat} {u v : List Bool} (h : EditLe k u v) : EditAlign k u v := by
  induction h with
  | refl m x => exact editAlign_refl m x
  | step hs _ ih => exact editAlign_of_editStep hs ih

private theorem eqB_of_editAlign0 {u v : List Bool} (h : EditAlign 0 u v) : eqB u v = true := by
  generalize hk : 0 = k at h
  induction h with
  | nil _ => rfl
  | eq _ a _ ih =>
    cases a <;> exact ih hk
  | sub _ _ _ _ => exact Nat.noConfusion hk
  | del _ _ _ => exact Nat.noConfusion hk
  | ins _ _ _ => exact Nat.noConfusion hk

private theorem editAlign_drop_right_head {k : Nat} {u : List Bool} {b : Bool} {ys : List Bool}
    (h : EditAlign k u (b :: ys)) : EditAlign (k + 1) u ys :=
  editAlign_symm (editAlign_of_ins1 (Del1C.here b ys) (editAlign_symm h))

private theorem editAlign_drop_left_head {k : Nat} {a : Bool} {xs v : List Bool}
    (h : EditAlign k (a :: xs) v) : EditAlign (k + 1) xs v :=
  editAlign_of_ins1 (Del1C.here a xs) h

private theorem editAlign_head_eq {k : Nat} {a : Bool} {xs ys : List Bool}
    (h : EditAlign k (a :: xs) (a :: ys)) : EditAlign k xs ys := by
  cases h with
  | eq _ _ h' => exact h'
  | sub _ _ h' => exact editAlign_mono (Nat.le_succ _) h'
  | del _ h' => exact editAlign_drop_right_head h'
  | ins _ h' => exact editAlign_drop_left_head h'

private theorem editAlign_nil_cons {k : Nat} {b : Bool} {ys : List Bool}
    (h : EditAlign (k + 1) [] (b :: ys)) : EditAlign k [] ys := by
  generalize hm : k + 1 = m at h
  generalize hu : ([] : List Bool) = u at h
  generalize hv : b :: ys = v at h
  cases h with
  | nil _ => nomatch hv
  | eq _ _ _ => nomatch hu
  | sub _ _ _ => nomatch hu
  | del _ _ => nomatch hu
  | ins _ h' =>
    cases Nat.succ.inj hm
    rcases List.cons.inj hv with ⟨_, hys⟩
    rw [← hys] at h'
    exact h'

private theorem editAlign_cons_nil {k : Nat} {a : Bool} {xs : List Bool}
    (h : EditAlign (k + 1) (a :: xs) []) : EditAlign k xs [] :=
  editAlign_symm (editAlign_nil_cons (editAlign_symm h))

private theorem editAlign_head_ne {k : Nat} {a b : Bool} {xs ys : List Bool}
    (hne : a ≠ b) (h : EditAlign (k + 1) (a :: xs) (b :: ys)) :
    EditAlign k xs ys ∨ EditAlign k xs (b :: ys) ∨ EditAlign k (a :: xs) ys := by
  generalize hm : k + 1 = m at h
  generalize hu : a :: xs = u at h
  generalize hv : b :: ys = v at h
  cases h with
  | nil _ => nomatch hu
  | eq _ _ _ =>
    rcases List.cons.inj hu with ⟨h1, _⟩
    rcases List.cons.inj hv with ⟨h2, _⟩
    exact False.elim (hne (h1.trans h2.symm))
  | sub _ _ h' =>
    cases Nat.succ.inj hm
    rcases List.cons.inj hu with ⟨_, hxs⟩
    rcases List.cons.inj hv with ⟨_, hys⟩
    rw [← hxs, ← hys] at h'
    exact Or.inl h'
  | del _ h' =>
    cases Nat.succ.inj hm
    rcases List.cons.inj hu with ⟨_, hxs⟩
    rw [← hxs] at h'
    exact Or.inr (Or.inl h')
  | ins _ h' =>
    cases Nat.succ.inj hm
    rcases List.cons.inj hv with ⟨_, hys⟩
    rw [← hys] at h'
    exact Or.inr (Or.inr h')

private theorem editStepLift_sound {k : Nat} {prev : List Bool → List Bool → Bool}
    (hprev : ∀ u v, EditAlign k u v → prev u v = true) :
    ∀ (u v : List Bool), EditAlign (k + 1) u v → editStepLift prev u v = true
  | [], [], _ => rfl
  | [], b :: ys, h => hprev [] ys (editAlign_nil_cons h)
  | a :: xs, [], h => hprev xs [] (editAlign_cons_nil h)
  | false :: xs, false :: ys, h => editStepLift_sound hprev xs ys (editAlign_head_eq h)
  | true :: xs, true :: ys, h => editStepLift_sound hprev xs ys (editAlign_head_eq h)
  | false :: xs, true :: ys, h => by
    change (match prev xs ys with | true => true | false => match prev xs (true :: ys) with | true => true | false => prev (false :: xs) ys) = true
    rcases editAlign_head_ne Bool.noConfusion h with h1 | h2 | h3
    · rw [hprev xs ys h1]
    · cases hp1 : prev xs ys with
      | true => rfl
      | false => rw [hprev xs (true :: ys) h2]
    · cases hp1 : prev xs ys with
      | true => rfl
      | false =>
        cases hp2 : prev xs (true :: ys) with
        | true => rfl
        | false => exact hprev (false :: xs) ys h3
  | true :: xs, false :: ys, h => by
    change (match prev xs ys with | true => true | false => match prev xs (false :: ys) with | true => true | false => prev (true :: xs) ys) = true
    rcases editAlign_head_ne Bool.noConfusion h with h1 | h2 | h3
    · rw [hprev xs ys h1]
    · cases hp1 : prev xs ys with
      | true => rfl
      | false => rw [hprev xs (false :: ys) h2]
    · cases hp1 : prev xs ys with
      | true => rfl
      | false =>
        cases hp2 : prev xs (false :: ys) with
        | true => rfl
        | false => exact hprev (true :: xs) ys h3

theorem editLe3_complete {u v : List Bool} (h : EditLe 3 u v) : editLe3 u v = true := by
  have h1 : ∀ x y, EditAlign 1 x y → editLe1 x y = true :=
    editStepLift_sound (fun _ _ ha => eqB_of_editAlign0 ha)
  have h2 : ∀ x y, EditAlign 2 x y → editLe2 x y = true :=
    editStepLift_sound h1
  have h3 : ∀ x y, EditAlign 3 x y → editLe3 x y = true :=
    editStepLift_sound h2
  exact h3 u v (editAlign_of_editLe h)

theorem allFarE_of_batch :
    ∀ (m : Nat) (C : List (List Bool)),
      checkBatchE m C = true → allFarE (C.drop m) = true → allFarE C = true
  | 0, _, _, hd => hd
  | _ + 1, [], _, _ => rfl
  | m + 1, w :: ws, hb, hd => by
    change (match rowFarE w ws with | false => false | true => checkBatchE m ws) = true at hb
    cases hr : rowFarE w ws with
    | false =>
      rw [hr] at hb
      exact Bool.noConfusion hb
    | true =>
      rw [hr] at hb
      have hrec : allFarE ws = true := allFarE_of_batch m ws hb hd
      change (match rowFarE w ws with | false => false | true => allFarE ws) = true
      rw [hr, hrec]

private theorem rowFarE_sound (w : List Bool) :
    ∀ (ws : List (List Bool)) (k : Nat) (hk : k < ws.length),
      rowFarE w ws = true → editLe3 w ws[k] = false
  | [], _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | v :: vs, 0, _, h => by
    change (match editLe3 w v with | true => false | false => rowFarE w vs) = true at h
    cases hc : editLe3 w v with
    | false => exact hc
    | true =>
      rw [hc] at h
      exact Bool.noConfusion h
  | v :: vs, k + 1, hk, h => by
    change (match editLe3 w v with | true => false | false => rowFarE w vs) = true at h
    cases hc : editLe3 w v with
    | true =>
      rw [hc] at h
      exact Bool.noConfusion h
    | false =>
      rw [hc] at h
      exact rowFarE_sound w vs k (Nat.lt_of_succ_lt_succ hk) h

private theorem allFarE_sound :
    ∀ (C : List (List Bool)) (i j : Nat) (hi : i < C.length) (hj : j < C.length),
      i < j → allFarE C = true → editLe3 C[i] C[j] = false
  | [], _, _, hi, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | w :: ws, 0, 0, _, _, hlt, _ => False.elim (Nat.lt_irrefl 0 hlt)
  | w :: ws, 0, j + 1, _, hj, _, h => by
    change (match rowFarE w ws with | false => false | true => allFarE ws) = true at h
    cases hr : rowFarE w ws with
    | false =>
      rw [hr] at h
      exact Bool.noConfusion h
    | true =>
      exact rowFarE_sound w ws j (Nat.lt_of_succ_lt_succ hj) hr
  | _ :: ws, i + 1, 0, _, _, hlt, _ => False.elim (Nat.not_lt_zero _ hlt)
  | w :: ws, i + 1, j + 1, hi, hj, hlt, h => by
    change (match rowFarE w ws with | false => false | true => allFarE ws) = true at h
    cases hr : rowFarE w ws with
    | false =>
      rw [hr] at h
      exact Bool.noConfusion h
    | true =>
      rw [hr] at h
      exact allFarE_sound ws i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
        (Nat.lt_of_succ_lt_succ hlt) h

private theorem editStep_symm {u v : List Bool} (h : EditStep u v) : EditStep v u := by
  cases h with
  | sub pre suf a b => exact EditStep.sub pre suf b a
  | del pre suf a => exact EditStep.ins pre suf a
  | ins pre suf a => exact EditStep.del pre suf a

private theorem editLe_snoc {k : Nat} {u w v : List Bool}
    (h1 : EditLe k u w) (h2 : EditStep w v) : EditLe (k + 1) u v := by
  induction h1 with
  | refl m _ => exact EditLe.step h2 (EditLe.refl m v)
  | step hs _ ih => exact EditLe.step hs (ih h2)

private theorem editLe_symm {k : Nat} {u v : List Bool} (h : EditLe k u v) : EditLe k v u := by
  induction h with
  | refl m x => exact EditLe.refl m x
  | step hs _ ih => exact editLe_snoc ih (editStep_symm hs)

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem allLengthsEq_sound (n : Nat) :
    ∀ {C : List (List Bool)}, C.all (fun w => w.length == n) = true → ∀ w ∈ C, w.length = n
  | [], _, _, hm => nomatch hm
  | x :: xs, h, w, hm => by
    change ((x.length == n) && xs.all (fun w => w.length == n)) = true at h
    have hx : (x.length == n) = true := bool_and_left h
    have hxs : xs.all (fun w => w.length == n) = true := bool_and_right h
    cases hm with
    | head _ => exact Nat.eq_of_beq_eq_true hx
    | tail _ hm' => exact allLengthsEq_sound n hxs w hm'

theorem validEdit4Code_of_farE (n m : Nat) (C : List (List Bool))
    (hlen : C.length = m)
    (hall : C.all (fun w => w.length == n) = true)
    (hfar : allFarE C = true) :
    ValidEdit4Code n m C := by
  refine ⟨hlen, allLengthsEq_sound n hall, ?_⟩
  intro i j hi hj hne hed
  cases Nat.lt_or_gt_of_ne hne with
  | inl hij =>
    have hf : editLe3 C[i] C[j] = false := allFarE_sound C i j hi hj hij hfar
    have ht : editLe3 C[i] C[j] = true := editLe3_complete hed
    rw [hf] at ht
    exact Bool.noConfusion ht
  | inr hji =>
    have hf : editLe3 C[j] C[i] = false := allFarE_sound C j i hj hi hji hfar
    have ht : editLe3 C[j] C[i] = true := editLe3_complete (editLe_symm hed)
    rw [hf] at ht
    exact Bool.noConfusion ht

private theorem list_drop_add {α : Type} :
    ∀ (a b : Nat) (l : List α), (l.drop a).drop b = l.drop (a + b)
  | 0, b, l => by
    change l.drop b = l.drop (0 + b)
    rw [Nat.zero_add]
  | a + 1, b, [] => by
    change [].drop b = [].drop (a + 1 + b)
    cases b <;> rfl
  | a + 1, b, _ :: xs => by
    rw [Nat.succ_add]
    exact list_drop_add a b xs

theorem allFarE_step_drop (start m : Nat) (C : List (List Bool))
    (hb : checkBatchE m (C.drop start) = true)
    (ht : allFarE (C.drop (start + m)) = true) :
    allFarE (C.drop start) = true := by
  rw [← list_drop_add start m C] at ht
  exact allFarE_of_batch m (C.drop start) hb ht

end Pilot2Core
