import Spec

/-!
Zero-axiom (`[]`) core proofs for `Pilot2B_YeungOrbitSweep`:
  1. `impostor_control` (`0101` vs `1010`: Hamming 4, Levenshtein ≤ 2)
  2. `wf_equiv` (`∀ k u v, EditLe k u v ↔ wfDist u v ≤ k`)
  3. Zero-axiom `S_3 × Z_2` edit-distance isometries (symbol permutations & string reversal).
-/

open AletheiaSpec

namespace ZeroAx

-- ===================== Zero-Axiom Sym, Bool, Nat Helpers =====================

theorem symEq_refl : ∀ (x : Sym), symEq x x = true
  | .s0 => rfl
  | .s1 => rfl
  | .s2 => rfl

theorem symEq_eq : ∀ {x y : Sym}, symEq x y = true → x = y
  | .s0, .s0, _ => rfl
  | .s1, .s1, _ => rfl
  | .s2, .s2, _ => rfl
  | .s0, .s1, h => Bool.noConfusion h
  | .s0, .s2, h => Bool.noConfusion h
  | .s1, .s0, h => Bool.noConfusion h
  | .s1, .s2, h => Bool.noConfusion h
  | .s2, .s0, h => Bool.noConfusion h
  | .s2, .s1, h => Bool.noConfusion h

theorem no_succ_le_zero : ∀ {n : Nat}, n + 1 ≤ 0 → False :=
  fun h => nomatch h

theorem ble_true_le : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_true_le (a := a) (b := b) h)

theorem ble_false_gt : ∀ {a b : Nat}, Nat.ble a b = false → b + 1 ≤ a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le _)
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_false_gt (a := a) (b := b) h)

theorem minNat_le_left (a b : Nat) : minNat a b ≤ a := by
  unfold minNat
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false => exact Nat.le_of_succ_le (ble_false_gt h)

theorem minNat_le_right (a b : Nat) : minNat a b ≤ b := by
  unfold minNat
  cases h : Nat.ble a b with
  | true => exact ble_true_le h
  | false => exact Nat.le_refl b

theorem le_minNat {x a b : Nat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ minNat a b := by
  unfold minNat
  cases Nat.ble a b with
  | true => exact ha
  | false => exact hb

theorem minNat_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    minNat a1 b1 ≤ minNat a2 b2 :=
  le_minNat (Nat.le_trans (minNat_le_left a1 b1) ha) (Nat.le_trans (minNat_le_right a1 b1) hb)

theorem minNat_le_or {a b k : Nat} (h : minNat a b ≤ k) : a ≤ k ∨ b ≤ k := by
  unfold minNat at h
  cases hble : Nat.ble a b with
  | true =>
    rw [hble] at h
    exact Or.inl h
  | false =>
    rw [hble] at h
    exact Or.inr h

theorem minNat_succ_right (a b : Nat) : minNat a b + 1 = minNat (a + 1) (b + 1) := by
  unfold minNat
  change (match Nat.ble a b with | true => a | false => b) + 1 =
         (match Nat.ble a b with | true => a + 1 | false => b + 1)
  cases Nat.ble a b with
  | true => rfl
  | false => rfl

-- ===================== Pure Structural Recursive Levenshtein `lev` =====================

def levAux (x : Sym) (levXs : List Sym → Nat) (xsLen : Nat) : List Sym → Nat
  | [] => xsLen + 1
  | y :: ys =>
    match symEq x y with
    | true => levXs ys
    | false => minNat (levXs (y :: ys) + 1) (minNat (levAux x levXs xsLen ys + 1) (levXs ys + 1))

def lev : List Sym → List Sym → Nat
  | [], v => v.length
  | x :: xs, v => levAux x (lev xs) xs.length v

theorem lev_nil_left (v : List Sym) : lev [] v = v.length := rfl
theorem lev_nil_right : ∀ (u : List Sym), lev u [] = u.length
  | [] => rfl
  | _ :: _ => rfl

theorem lev_cons_cons (x : Sym) (xs : List Sym) (y : Sym) (ys : List Sym) :
    lev (x :: xs) (y :: ys) =
      match symEq x y with
      | true => lev xs ys
      | false => minNat (lev xs (y :: ys) + 1) (minNat (lev (x :: xs) ys + 1) (lev xs ys + 1)) := rfl

-- ===================== Equivalence: `wfDist u v = lev u v` =====================

def levList (u : List Sym) : List Sym → List Nat
  | [] => [lev u []]
  | y :: ys => lev u (y :: ys) :: levList u ys

theorem initRow_eq_levList : ∀ (v : List Sym), initRow v = levList [] v
  | [] => rfl
  | _ :: ys => congrArg (fun t => (ys.length + 1) :: t) (initRow_eq_levList ys)

theorem stepRow_eq_levList (x : Sym) (xs : List Sym) :
    ∀ (v : List Sym), stepRow x v (levList xs v) = levList (x :: xs) v
  | [] => by
    change [lev xs [] + 1] = [xs.length + 1]
    rw [lev_nil_right]
  | y :: ys => by
    change (let rest := stepRow x ys (levList xs ys)
            match rest with
            | [] => []
            | right :: _ =>
              match levList xs ys with
              | [] => rest
              | diag :: _ =>
                let cell :=
                  match symEq x y with
                  | true => diag
                  | false => minNat (lev xs (y :: ys) + 1) (minNat (right + 1) (diag + 1))
                cell :: rest) = lev (x :: xs) (y :: ys) :: levList (x :: xs) ys
    rw [stepRow_eq_levList x xs ys]
    cases ys with
    | nil => rfl
    | cons _ _ => rfl

theorem dpRow_eq_levList : ∀ (u v : List Sym), dpRow u v = levList u v
  | [], v => initRow_eq_levList v
  | x :: xs, v => by
    change stepRow x v (dpRow xs v) = levList (x :: xs) v
    rw [dpRow_eq_levList xs v]
    exact stepRow_eq_levList x xs v

theorem wfDist_eq_lev (u v : List Sym) : wfDist u v = lev u v := by
  unfold wfDist
  rw [dpRow_eq_levList u v]
  cases v with
  | nil => rfl
  | cons _ _ => rfl

-- ===================== Direction 1: `EditLe k u v → lev u v ≤ k` =====================

theorem lev_self : ∀ (u : List Sym), lev u u = 0
  | [] => rfl
  | x :: xs => by
    rw [lev_cons_cons, symEq_refl]
    exact lev_self xs

private theorem lev_left_of_right (x : Sym) (xs : List Sym)
    (hR : ∀ y ys, lev xs (y :: ys) ≤ lev xs ys + 1 ∧ lev xs ys ≤ lev xs (y :: ys) + 1) :
    ∀ (v : List Sym), lev (x :: xs) v ≤ lev xs v + 1 ∧ lev xs v ≤ lev (x :: xs) v + 1
  | [] => by
    rw [lev_nil_right, lev_nil_right]
    exact ⟨Nat.le_refl _, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))⟩
  | y :: ys => by
    have hys := lev_left_of_right x xs hR ys
    have hr := hR y ys
    rw [lev_cons_cons]
    cases symEq x y with
    | true => exact ⟨hr.2, hr.1⟩
    | false =>
      constructor
      · exact minNat_le_left _ _
      · rw [minNat_succ_right, minNat_succ_right]
        refine le_minNat ?_ (le_minNat ?_ ?_)
        · exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))
        · exact Nat.le_trans hr.1 (Nat.succ_le_succ hys.2)
        · exact Nat.le_succ_of_le hr.1

theorem lev_right_bounds :
    ∀ (u : List Sym) (y : Sym) (ys : List Sym),
      lev u (y :: ys) ≤ lev u ys + 1 ∧ lev u ys ≤ lev u (y :: ys) + 1
  | [], _, ys => ⟨Nat.le_refl _, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))⟩
  | x :: xs, y, ys => by
    have hR := lev_right_bounds xs
    have hL := lev_left_of_right x xs hR
    rw [lev_cons_cons]
    cases symEq x y with
    | true => exact ⟨(hL ys).2, (hL ys).1⟩
    | false =>
      constructor
      · exact Nat.le_trans (minNat_le_right _ _) (minNat_le_left _ _)
      · rw [minNat_succ_right, minNat_succ_right]
        refine le_minNat ?_ (le_minNat ?_ ?_)
        · exact Nat.le_trans (hL ys).1 (Nat.succ_le_succ (hR y ys).2)
        · exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))
        · exact Nat.le_succ_of_le (hL ys).1

theorem lev_left_bounds (x : Sym) (xs : List Sym) (v : List Sym) :
    lev (x :: xs) v ≤ lev xs v + 1 ∧ lev xs v ≤ lev (x :: xs) v + 1 :=
  lev_left_of_right x xs (lev_right_bounds xs) v

theorem lev_cons_le_diag (a : Sym) (xs : List Sym) (y : Sym) (ys : List Sym) :
    lev (a :: xs) (y :: ys) ≤ lev xs ys + 1 := by
  rw [lev_cons_cons]
  cases symEq a y with
  | true => exact Nat.le_succ_of_le (Nat.le_refl _)
  | false => exact Nat.le_trans (minNat_le_right _ _) (minNat_le_right _ _)

theorem lev_sub_head (a b : Sym) (xs : List Sym) :
    ∀ (v : List Sym), lev (a :: xs) v ≤ lev (b :: xs) v + 1
  | [] => by
    rw [lev_nil_right, lev_nil_right]
    exact Nat.le_succ_of_le (Nat.le_refl _)
  | y :: ys => by
    have ih := lev_sub_head a b xs ys
    rw [lev_cons_cons b xs y ys]
    cases symEq b y with
    | true => exact lev_cons_le_diag a xs y ys
    | false =>
      rw [minNat_succ_right, minNat_succ_right]
      refine le_minNat ?_ (le_minNat ?_ ?_)
      · exact Nat.le_succ_of_le (lev_left_bounds a xs (y :: ys)).1
      · exact Nat.le_trans (lev_right_bounds (a :: xs) y ys).1 (Nat.succ_le_succ ih)
      · exact Nat.le_succ_of_le (lev_cons_le_diag a xs y ys)

private theorem lev_cons_mono_step (p : Sym) (u w : List Sym)
    (h : ∀ v, lev u v ≤ lev w v + 1) :
    ∀ (v : List Sym), lev (p :: u) v ≤ lev (p :: w) v + 1
  | [] => by
    have h0 := h []
    rw [lev_nil_right, lev_nil_right] at h0
    rw [lev_nil_right, lev_nil_right]
    exact Nat.succ_le_succ h0
  | y :: ys => by
    have ih := lev_cons_mono_step p u w h ys
    rw [lev_cons_cons p u y ys, lev_cons_cons p w y ys]
    cases symEq p y with
    | true => exact h ys
    | false =>
      rw [minNat_succ_right, minNat_succ_right]
      exact minNat_mono (Nat.succ_le_succ (h (y :: ys)))
        (minNat_mono (Nat.succ_le_succ ih) (Nat.succ_le_succ (h ys)))

theorem lev_prefix_mono (pre : List Sym) (u w : List Sym)
    (h : ∀ v, lev u v ≤ lev w v + 1) :
    ∀ (v : List Sym), lev (pre ++ u) v ≤ lev (pre ++ w) v + 1 :=
  match pre with
  | [] => h
  | p :: pre' => lev_cons_mono_step p (pre' ++ u) (pre' ++ w) (lev_prefix_mono pre' u w h)

theorem lev_editStep_le {u w : List Sym} (hs : EditStep u w) (v : List Sym) :
    lev u v ≤ lev w v + 1 := by
  cases hs with
  | sub pre suf a b => exact lev_prefix_mono pre (a :: suf) (b :: suf) (lev_sub_head a b suf) v
  | del pre suf a   => exact lev_prefix_mono pre (a :: suf) suf (fun v' => (lev_left_bounds a suf v').1) v
  | ins pre suf a   => exact lev_prefix_mono pre suf (a :: suf) (fun v' => (lev_left_bounds a suf v').2) v

theorem lev_le_of_editLe : ∀ {k : Nat} {u v : List Sym}, EditLe k u v → lev u v ≤ k
  | _, u, _, EditLe.refl _ _ => by
    rw [lev_self u]
    exact Nat.zero_le _
  | _ + 1, u, v, EditLe.step hs hrest =>
    Nat.le_trans (lev_editStep_le hs v) (Nat.succ_le_succ (lev_le_of_editLe hrest))

-- ===================== Direction 2: `lev u v ≤ k → EditLe k u v` =====================

theorem editLe_mono {k1 k2 : Nat} {u v : List Sym} (hk : k1 ≤ k2) :
    EditLe k1 u v → EditLe k2 u v := by
  intro h
  induction h generalizing k2 with
  | refl _ u => exact EditLe.refl k2 u
  | step hs _ ih =>
    cases k2 with
    | zero => exact False.elim (no_succ_le_zero hk)
    | succ k2' => exact EditLe.step hs (ih (Nat.le_of_succ_le_succ hk))

theorem editStep_cons (x : Sym) {u w : List Sym} (h : EditStep u w) :
    EditStep (x :: u) (x :: w) := by
  cases h with
  | sub pre suf a b => exact EditStep.sub (x :: pre) suf a b
  | del pre suf a   => exact EditStep.del (x :: pre) suf a
  | ins pre suf a   => exact EditStep.ins (x :: pre) suf a

theorem editLe_cons (x : Sym) {k : Nat} {u v : List Sym} (h : EditLe k u v) :
    EditLe k (x :: u) (x :: v) := by
  induction h with
  | refl k u => exact EditLe.refl k (x :: u)
  | step hs _ ih => exact EditLe.step (editStep_cons x hs) ih

theorem editLe_nil_left : ∀ (v : List Sym), EditLe v.length [] v
  | [] => EditLe.refl 0 []
  | y :: ys =>
    EditLe.step (EditStep.ins [] [] y) (editLe_cons y (editLe_nil_left ys))

theorem editLe_nil_right : ∀ (u : List Sym), EditLe u.length u []
  | [] => EditLe.refl 0 []
  | x :: xs =>
    EditLe.step (EditStep.del [] xs x) (editLe_nil_right xs)

private theorem editLe_of_lev_le_cons (x : Sym) (xs : List Sym)
    (ih_xs : ∀ (v : List Sym) (k : Nat), lev xs v ≤ k → EditLe k xs v) :
    ∀ (v : List Sym) (k : Nat), lev (x :: xs) v ≤ k → EditLe k (x :: xs) v
  | [], k, h => editLe_mono h (editLe_nil_right (x :: xs))
  | y :: ys, k, h => by
    rw [lev_cons_cons] at h
    cases hxy : symEq x y with
    | true =>
      rw [hxy] at h
      have heq := symEq_eq hxy
      rw [heq]
      exact editLe_cons y (ih_xs ys k h)
    | false =>
      rw [hxy] at h
      cases minNat_le_or h with
      | inl hdel =>
        cases k with
        | zero => exact False.elim (no_succ_le_zero hdel)
        | succ k' =>
          exact EditLe.step (EditStep.del [] xs x)
            (ih_xs (y :: ys) k' (Nat.le_of_succ_le_succ hdel))
      | inr hrest =>
        cases minNat_le_or hrest with
        | inl hins =>
          cases k with
          | zero => exact False.elim (no_succ_le_zero hins)
          | succ k' =>
            exact EditLe.step (EditStep.ins [] (x :: xs) y)
              (editLe_cons y (editLe_of_lev_le_cons x xs ih_xs ys k' (Nat.le_of_succ_le_succ hins)))
        | inr hsub =>
          cases k with
          | zero => exact False.elim (no_succ_le_zero hsub)
          | succ k' =>
            exact EditLe.step (EditStep.sub [] xs x y)
              (editLe_cons y (ih_xs ys k' (Nat.le_of_succ_le_succ hsub)))

theorem editLe_of_lev_le : ∀ (u v : List Sym) (k : Nat), lev u v ≤ k → EditLe k u v
  | [], v, k, h => editLe_mono h (editLe_nil_left v)
  | x :: xs, v, k, h => editLe_of_lev_le_cons x xs (editLe_of_lev_le xs) v k h

-- ===================== S_3 × Z_2 Exact Isometries (Zero Axioms) =====================

private theorem append_nil : ∀ (a : List Sym), a ++ [] = a
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (append_nil xs)

private theorem append_assoc : ∀ (a b c : List Sym), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => congrArg (x :: ·) (append_assoc xs b c)

private theorem map_append_cons (p : Sym → Sym) (pre suf : List Sym) (a : Sym) :
    (pre ++ a :: suf).map p = pre.map p ++ p a :: suf.map p := by
  induction pre with
  | nil => rfl
  | cons x xs ih => exact congrArg (p x :: ·) ih

private theorem map_append (p : Sym → Sym) (pre suf : List Sym) :
    (pre ++ suf).map p = pre.map p ++ suf.map p := by
  induction pre with
  | nil => rfl
  | cons x xs ih => exact congrArg (p x :: ·) ih

theorem editStep_map (p : Sym → Sym) {u w : List Sym} (h : EditStep u w) :
    EditStep (u.map p) (w.map p) := by
  cases h with
  | sub pre suf a b =>
    rw [map_append_cons, map_append_cons]
    exact EditStep.sub (pre.map p) (suf.map p) (p a) (p b)
  | del pre suf a =>
    rw [map_append_cons, map_append]
    exact EditStep.del (pre.map p) (suf.map p) (p a)
  | ins pre suf a =>
    rw [map_append, map_append_cons]
    exact EditStep.ins (pre.map p) (suf.map p) (p a)

theorem editLe_map (p : Sym → Sym) {k : Nat} {u v : List Sym} (h : EditLe k u v) :
    EditLe k (u.map p) (v.map p) := by
  induction h with
  | refl _k u => exact EditLe.refl _k (u.map p)
  | step hs _ ih => exact EditLe.step (editStep_map p hs) ih

private theorem revAux_append : ∀ (a b c : List Sym),
    List.reverseAux (a ++ b) c = List.reverseAux b (List.reverseAux a c)
  | [], _, _ => rfl
  | x :: xs, b, c => revAux_append xs b (x :: c)

private theorem revAux_eq_append : ∀ (a c : List Sym),
    List.reverseAux a c = List.reverseAux a [] ++ c
  | [], _ => rfl
  | x :: xs, c => by
    change List.reverseAux xs (x :: c) = List.reverseAux xs [x] ++ c
    rw [revAux_eq_append xs (x :: c), revAux_eq_append xs [x], append_assoc]
    rfl

private theorem rev_append (a b : List Sym) : (a ++ b).reverse = b.reverse ++ a.reverse := by
  change List.reverseAux (a ++ b) [] = List.reverseAux b [] ++ List.reverseAux a []
  rw [revAux_append, revAux_eq_append]

private theorem rev_append_cons (pre suf : List Sym) (a : Sym) :
    (pre ++ a :: suf).reverse = suf.reverse ++ a :: pre.reverse := by
  have h1 : pre ++ a :: suf = pre ++ ([a] ++ suf) := rfl
  rw [h1, rev_append, rev_append]
  change (suf.reverse ++ [a]) ++ pre.reverse = suf.reverse ++ a :: pre.reverse
  rw [append_assoc]
  rfl

theorem editStep_reverse {u w : List Sym} (h : EditStep u w) :
    EditStep u.reverse w.reverse := by
  cases h with
  | sub pre suf a b =>
    rw [rev_append_cons, rev_append_cons]
    exact EditStep.sub suf.reverse pre.reverse a b
  | del pre suf a =>
    rw [rev_append_cons, rev_append]
    exact EditStep.del suf.reverse pre.reverse a
  | ins pre suf a =>
    rw [rev_append, rev_append_cons]
    exact EditStep.ins suf.reverse pre.reverse a

theorem editLe_reverse {k : Nat} {u v : List Sym} (h : EditLe k u v) :
    EditLe k u.reverse v.reverse := by
  induction h with
  | refl k u => exact EditLe.refl k u.reverse
  | step hs _ ih => exact EditLe.step (editStep_reverse hs) ih

theorem editStep_symm {u w : List Sym} (h : EditStep u w) : EditStep w u := by
  cases h with
  | sub pre suf a b => exact EditStep.sub pre suf b a
  | del pre suf a   => exact EditStep.ins pre suf a
  | ins pre suf a   => exact EditStep.del pre suf a

theorem editLe_trans {k1 k2 : Nat} {u w v : List Sym}
    (h1 : EditLe k1 u w) (h2 : EditLe k2 w v) : EditLe (k1 + k2) u v := by
  induction h1 with
  | refl k1 u =>
    have hle : k2 ≤ k1 + k2 := Nat.le_add_left k2 k1
    exact editLe_mono hle h2
  | step hs _ ih =>
    have hstep := EditLe.step hs (ih h2)
    rw [Nat.succ_add]
    exact hstep

theorem editLe_symm {k : Nat} {u v : List Sym} (h : EditLe k u v) : EditLe k v u := by
  induction h with
  | refl k u => exact EditLe.refl k u
  | step hs _ ih =>
    have h1 : EditLe 1 _ _ := EditLe.step (editStep_symm hs) (EditLe.refl 0 _)
    exact editLe_trans ih h1

end ZeroAx

-- ===================== Headline Locked Warmup Theorems =====================

theorem impostor_control : AletheiaSpec.ImpostorControlProp := by
  constructor
  · rfl
  · refine EditLe.step
      (EditStep.del [] [.s1, .s0, .s1] .s0)
      (EditLe.step
        (EditStep.ins [.s1, .s0, .s1] [] .s0)
        (EditLe.refl 0 [.s1, .s0, .s1, .s0]))

theorem wf_equiv : AletheiaSpec.WfEquivProp := by
  intro k u v
  rw [ZeroAx.wfDist_eq_lev u v]
  exact ⟨ZeroAx.lev_le_of_editLe, ZeroAx.editLe_of_lev_le u v k⟩
