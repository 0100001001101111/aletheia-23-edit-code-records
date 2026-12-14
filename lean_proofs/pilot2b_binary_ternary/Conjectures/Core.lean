import Spec

/-!
Zero-axiom (`[]`) verification engine for Pilot 2B fixed-length, variable-length,
and `S_3 × Z_2` orbit-compressed edit-distance codes.
-/

namespace Pilot2BCore

open AletheiaSpec

-- ===================== Self-Contained Local Helpers (Decoupled from Warmup Internals for B5 Selftest) =====================

theorem symEq_refl : ∀ (x : Sym), symEq x x = true
  | .s0 => rfl | .s1 => rfl | .s2 => rfl

theorem symEq_eq : ∀ {x y : Sym}, symEq x y = true → x = y
  | .s0, .s0, _ => rfl | .s1, .s1, _ => rfl | .s2, .s2, _ => rfl
  | .s0, .s1, h => Bool.noConfusion h | .s0, .s2, h => Bool.noConfusion h
  | .s1, .s0, h => Bool.noConfusion h | .s1, .s2, h => Bool.noConfusion h
  | .s2, .s0, h => Bool.noConfusion h | .s2, .s1, h => Bool.noConfusion h

theorem no_succ_le_zero : ∀ {n : Nat}, n + 1 ≤ 0 → False := fun h => nomatch h

theorem ble_true_le : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_true_le (a := a) (b := b) h)

theorem minNat_succ_right (a b : Nat) : minNat a b + 1 = minNat (a + 1) (b + 1) := by
  unfold minNat
  change (match Nat.ble a b with | true => a | false => b) + 1 =
         (match Nat.ble a b with | true => a + 1 | false => b + 1)
  cases Nat.ble a b with
  | true => rfl
  | false => rfl

private def levAux (x : Sym) (levXs : List Sym → Nat) (xsLen : Nat) : List Sym → Nat
  | [] => xsLen + 1
  | y :: ys =>
    match symEq x y with
    | true => levXs ys
    | false => minNat (levXs (y :: ys) + 1) (minNat (levAux x levXs xsLen ys + 1) (levXs ys + 1))

private def lev : List Sym → List Sym → Nat
  | [], v => v.length
  | x :: xs, v => levAux x (lev xs) xs.length v

private theorem lev_nil_right : ∀ (u : List Sym), lev u [] = u.length
  | [] => rfl | _ :: _ => rfl

private theorem lev_cons_cons (x : Sym) (xs : List Sym) (y : Sym) (ys : List Sym) :
    lev (x :: xs) (y :: ys) =
      match symEq x y with
      | true => lev xs ys
      | false => minNat (lev xs (y :: ys) + 1) (minNat (lev (x :: xs) ys + 1) (lev xs ys + 1)) := rfl

private def levList (u : List Sym) : List Sym → List Nat
  | [] => [lev u []]
  | y :: ys => lev u (y :: ys) :: levList u ys

private theorem initRow_eq_levList : ∀ (v : List Sym), initRow v = levList [] v
  | [] => rfl
  | _ :: ys => congrArg (fun t => (ys.length + 1) :: t) (initRow_eq_levList ys)

private theorem stepRow_eq_levList (x : Sym) (xs : List Sym) :
    ∀ (v : List Sym), stepRow x v (levList xs v) = levList (x :: xs) v
  | [] => by change [lev xs [] + 1] = [xs.length + 1]; rw [lev_nil_right]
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
    cases ys with | nil => rfl | cons _ _ => rfl

private theorem dpRow_eq_levList : ∀ (u v : List Sym), dpRow u v = levList u v
  | [], v => initRow_eq_levList v
  | x :: xs, v => by
    change stepRow x v (dpRow xs v) = levList (x :: xs) v
    rw [dpRow_eq_levList xs v]
    exact stepRow_eq_levList x xs v


private theorem ble_false_gt : ∀ {a b : Nat}, Nat.ble a b = false → b + 1 ≤ a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le _)
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_false_gt (a := a) (b := b) h)

private theorem minNat_le_left (a b : Nat) : minNat a b ≤ a := by
  unfold minNat
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false => exact Nat.le_of_succ_le (ble_false_gt h)

private theorem minNat_le_right (a b : Nat) : minNat a b ≤ b := by
  unfold minNat
  cases h : Nat.ble a b with
  | true => exact ble_true_le h
  | false => exact Nat.le_refl b

private theorem le_minNat {x a b : Nat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ minNat a b := by
  unfold minNat
  cases Nat.ble a b with
  | true => exact ha
  | false => exact hb

private theorem minNat_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    minNat a1 b1 ≤ minNat a2 b2 :=
  le_minNat (Nat.le_trans (minNat_le_left a1 b1) ha) (Nat.le_trans (minNat_le_right a1 b1) hb)

private theorem lev_self : ∀ (u : List Sym), lev u u = 0
  | [] => rfl
  | x :: xs => by rw [lev_cons_cons, symEq_refl]; exact lev_self xs

private theorem lev_left_of_right (x : Sym) (xs : List Sym)
    (hR : ∀ y ys, lev xs (y :: ys) ≤ lev xs ys + 1 ∧ lev xs ys ≤ lev xs (y :: ys) + 1) :
    ∀ (v : List Sym), lev (x :: xs) v ≤ lev xs v + 1 ∧ lev xs v ≤ lev (x :: xs) v + 1
  | [] => by rw [lev_nil_right, lev_nil_right]; exact ⟨Nat.le_refl _, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))⟩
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

private theorem lev_right_bounds :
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

private theorem lev_left_bounds (x : Sym) (xs : List Sym) (v : List Sym) :
    lev (x :: xs) v ≤ lev xs v + 1 ∧ lev xs v ≤ lev (x :: xs) v + 1 :=
  lev_left_of_right x xs (lev_right_bounds xs) v

private theorem lev_cons_le_diag (a : Sym) (xs : List Sym) (y : Sym) (ys : List Sym) :
    lev (a :: xs) (y :: ys) ≤ lev xs ys + 1 := by
  rw [lev_cons_cons]
  cases symEq a y with
  | true => exact Nat.le_succ_of_le (Nat.le_refl _)
  | false => exact Nat.le_trans (minNat_le_right _ _) (minNat_le_right _ _)

private theorem lev_sub_head (a b : Sym) (xs : List Sym) :
    ∀ (v : List Sym), lev (a :: xs) v ≤ lev (b :: xs) v + 1
  | [] => by rw [lev_nil_right, lev_nil_right]; exact Nat.le_succ_of_le (Nat.le_refl _)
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

private theorem lev_prefix_mono (pre : List Sym) (u w : List Sym)
    (h : ∀ v, lev u v ≤ lev w v + 1) :
    ∀ (v : List Sym), lev (pre ++ u) v ≤ lev (pre ++ w) v + 1 :=
  match pre with
  | [] => h
  | p :: pre' => lev_cons_mono_step p (pre' ++ u) (pre' ++ w) (lev_prefix_mono pre' u w h)

private theorem lev_editStep_le {u w : List Sym} (hs : EditStep u w) (v : List Sym) :
    lev u v ≤ lev w v + 1 := by
  cases hs with
  | sub pre suf a b => exact lev_prefix_mono pre (a :: suf) (b :: suf) (lev_sub_head a b suf) v
  | del pre suf a   => exact lev_prefix_mono pre (a :: suf) suf (fun v' => (lev_left_bounds a suf v').1) v
  | ins pre suf a   => exact lev_prefix_mono pre suf (a :: suf) (fun v' => (lev_left_bounds a suf v').2) v

private theorem lev_le_of_editLe : ∀ {k : Nat} {u v : List Sym}, EditLe k u v → lev u v ≤ k
  | _, u, _, EditLe.refl _ _ => by rw [lev_self u]; exact Nat.zero_le _
  | _ + 1, u, v, EditLe.step hs hrest =>
    Nat.le_trans (lev_editStep_le hs v) (Nat.succ_le_succ (lev_le_of_editLe hrest))

private theorem wfDist_eq_lev (u v : List Sym) : wfDist u v = lev u v := by
  unfold wfDist; rw [dpRow_eq_levList u v]
  cases v with | nil => rfl | cons _ _ => rfl

private theorem append_assoc_s : ∀ (a b c : List Sym), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => congrArg (x :: ·) (append_assoc_s xs b c)

private theorem map_append_cons_s (p : Sym → Sym) (pre suf : List Sym) (a : Sym) :
    (pre ++ a :: suf).map p = pre.map p ++ p a :: suf.map p := by
  induction pre with | nil => rfl | cons x xs ih => exact congrArg (p x :: ·) ih

private theorem map_append_s (p : Sym → Sym) (pre suf : List Sym) :
    (pre ++ suf).map p = pre.map p ++ suf.map p := by
  induction pre with | nil => rfl | cons x xs ih => exact congrArg (p x :: ·) ih

private theorem editStep_map (p : Sym → Sym) {u w : List Sym} (h : EditStep u w) :
    EditStep (u.map p) (w.map p) := by
  cases h with
  | sub pre suf a b => rw [map_append_cons_s, map_append_cons_s]; exact EditStep.sub (pre.map p) (suf.map p) (p a) (p b)
  | del pre suf a => rw [map_append_cons_s, map_append_s]; exact EditStep.del (pre.map p) (suf.map p) (p a)
  | ins pre suf a => rw [map_append_s, map_append_cons_s]; exact EditStep.ins (pre.map p) (suf.map p) (p a)

private theorem editLe_map (p : Sym → Sym) {k : Nat} {u v : List Sym} (h : EditLe k u v) :
    EditLe k (u.map p) (v.map p) := by
  induction h with
  | refl _k u => exact EditLe.refl _k (u.map p)
  | step hs _ ih => exact EditLe.step (editStep_map p hs) ih

private theorem revAux_append_s : ∀ (a b c : List Sym),
    List.reverseAux (a ++ b) c = List.reverseAux b (List.reverseAux a c)
  | [], _, _ => rfl
  | x :: xs, b, c => revAux_append_s xs b (x :: c)

private theorem revAux_eq_append_s : ∀ (a c : List Sym),
    List.reverseAux a c = List.reverseAux a [] ++ c
  | [], _ => rfl
  | x :: xs, c => by
    change List.reverseAux xs (x :: c) = List.reverseAux xs [x] ++ c
    rw [revAux_eq_append_s xs (x :: c), revAux_eq_append_s xs [x], append_assoc_s]; rfl

private theorem rev_append_s (a b : List Sym) : (a ++ b).reverse = b.reverse ++ a.reverse := by
  change List.reverseAux (a ++ b) [] = List.reverseAux b [] ++ List.reverseAux a []
  rw [revAux_append_s, revAux_eq_append_s]

private theorem rev_append_cons_s (pre suf : List Sym) (a : Sym) :
    (pre ++ a :: suf).reverse = suf.reverse ++ a :: pre.reverse := by
  have h1 : pre ++ a :: suf = pre ++ ([a] ++ suf) := rfl
  rw [h1, rev_append_s, rev_append_s]
  change (suf.reverse ++ [a]) ++ pre.reverse = suf.reverse ++ a :: pre.reverse
  rw [append_assoc_s]; rfl

private theorem editStep_reverse {u w : List Sym} (h : EditStep u w) : EditStep u.reverse w.reverse := by
  cases h with
  | sub pre suf a b => rw [rev_append_cons_s, rev_append_cons_s]; exact EditStep.sub suf.reverse pre.reverse a b
  | del pre suf a => rw [rev_append_cons_s, rev_append_s]; exact EditStep.del suf.reverse pre.reverse a
  | ins pre suf a => rw [rev_append_s, rev_append_cons_s]; exact EditStep.ins suf.reverse pre.reverse a

private theorem editLe_reverse {k : Nat} {u v : List Sym} (h : EditLe k u v) : EditLe k u.reverse v.reverse := by
  induction h with
  | refl _k u => exact EditLe.refl _k u.reverse
  | step hs _ ih => exact EditLe.step (editStep_reverse hs) ih

private theorem editLe_mono {k1 k2 : Nat} {u v : List Sym} (hk : k1 ≤ k2) : EditLe k1 u v → EditLe k2 u v := by
  intro h
  induction h generalizing k2 with
  | refl _ u => exact EditLe.refl k2 u
  | step hs _ ih =>
    cases k2 with
    | zero => exact False.elim (no_succ_le_zero hk)
    | succ k2' => exact EditLe.step hs (ih (Nat.le_of_succ_le_succ hk))

private theorem editLe_trans {k1 k2 : Nat} {u w v : List Sym}
    (h1 : EditLe k1 u w) (h2 : EditLe k2 w v) : EditLe (k1 + k2) u v := by
  induction h1 with
  | refl k1 u => exact editLe_mono (Nat.le_add_left k2 k1) h2
  | step hs _ ih => rw [Nat.succ_add]; exact EditLe.step hs (ih h2)

private theorem editStep_symm {u w : List Sym} (h : EditStep u w) : EditStep w u := by
  cases h with
  | sub pre suf a b => exact EditStep.sub pre suf b a
  | del pre suf a => exact EditStep.ins pre suf a
  | ins pre suf a => exact EditStep.del pre suf a

private theorem editLe_symm {k : Nat} {u v : List Sym} (h : EditLe k u v) : EditLe k v u := by
  induction h with
  | refl _k u => exact EditLe.refl _k u
  | step hs _ ih => exact editLe_trans ih (EditLe.step (editStep_symm hs) (EditLe.refl 0 _))


-- ===================== Word & List Equality / Membership (Zero Axioms) =====================

def wordEq : List Sym → List Sym → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    match symEq x y with
    | true => wordEq xs ys
    | false => false

theorem wordEq_refl : ∀ (w : List Sym), wordEq w w = true
  | [] => rfl
  | x :: xs => by
    change (match symEq x x with | true => wordEq xs xs | false => false) = true
    rw [symEq_refl x]
    exact wordEq_refl xs

theorem wordEq_sound : ∀ {u v : List Sym}, wordEq u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    change (match symEq x y with | true => wordEq xs ys | false => false) = true at h
    cases hxy : symEq x y with
    | false =>
      rw [hxy] at h
      exact Bool.noConfusion h
    | true =>
      rw [hxy] at h
      rw [symEq_eq hxy, wordEq_sound h]

theorem wordEq_false_ne {u v : List Sym} (h : wordEq u v = false) : u ≠ v := by
  intro heq
  rw [heq, wordEq_refl] at h
  exact Bool.noConfusion h

theorem wordEq_ne_false {u v : List Sym} (hne : u ≠ v) : wordEq u v = false := by
  cases h : wordEq u v with
  | false => rfl
  | true => exact False.elim (hne (wordEq_sound h))

def memWord (x : List Sym) : List (List Sym) → Bool
  | [] => false
  | y :: ys =>
    match wordEq x y with
    | true => true
    | false => memWord x ys

theorem memWord_true_mem (x : List Sym) : ∀ {L : List (List Sym)}, memWord x L = true → x ∈ L
  | [], h => Bool.noConfusion h
  | y :: ys, h => by
    change (match wordEq x y with | true => true | false => memWord x ys) = true at h
    cases hxy : wordEq x y with
    | true =>
      rw [wordEq_sound hxy]
      exact List.Mem.head _
    | false =>
      rw [hxy] at h
      exact List.Mem.tail _ (memWord_true_mem x h)

theorem memWord_of_mem (x : List Sym) : ∀ {L : List (List Sym)}, x ∈ L → memWord x L = true
  | [], h => nomatch h
  | y :: ys, h => by
    change (match wordEq x y with | true => true | false => memWord x ys) = true
    cases h with
    | head _ => rw [wordEq_refl]
    | tail _ hm =>
      cases wordEq x y with
      | true => rfl
      | false => exact memWord_of_mem x hm

-- ===================== Strict Zero-Thunk `Cap5` DP Engine (Zero Axioms) =====================
-- Forces every cell to a constant constructor `c0..c5` and every row via `revCap`,
-- achieving 4x-5x faster kernel reduction and much lower RAM across all n <= 16, d <= 5.

inductive Cap5 : Type where
  | c0 | c1 | c2 | c3 | c4 | c5

def capVal : Cap5 → Nat
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3 | .c4 => 4 | .c5 => 5

def toCap5 : Nat → Cap5
  | 0 => .c0 | 1 => .c1 | 2 => .c2 | 3 => .c3 | 4 => .c4 | _ + 5 => .c5

def succ5 : Cap5 → Cap5
  | .c0 => .c1 | .c1 => .c2 | .c2 => .c3 | .c3 => .c4 | .c4 => .c5 | .c5 => .c5

def min5 : Cap5 → Cap5 → Cap5
  | .c0, .c0 => .c0 | .c0, .c1 => .c0 | .c0, .c2 => .c0 | .c0, .c3 => .c0 | .c0, .c4 => .c0 | .c0, .c5 => .c0
  | .c1, .c0 => .c0 | .c1, .c1 => .c1 | .c1, .c2 => .c1 | .c1, .c3 => .c1 | .c1, .c4 => .c1 | .c1, .c5 => .c1
  | .c2, .c0 => .c0 | .c2, .c1 => .c1 | .c2, .c2 => .c2 | .c2, .c3 => .c2 | .c2, .c4 => .c2 | .c2, .c5 => .c2
  | .c3, .c0 => .c0 | .c3, .c1 => .c1 | .c3, .c2 => .c2 | .c3, .c3 => .c3 | .c3, .c4 => .c3 | .c3, .c5 => .c3
  | .c4, .c0 => .c0 | .c4, .c1 => .c1 | .c4, .c2 => .c2 | .c4, .c3 => .c3 | .c4, .c4 => .c4 | .c4, .c5 => .c4
  | .c5, .c0 => .c0 | .c5, .c1 => .c1 | .c5, .c2 => .c2 | .c5, .c3 => .c3 | .c5, .c4 => .c4 | .c5, .c5 => .c5

private theorem toCap5_succ : ∀ (n : Nat), toCap5 (n + 1) = succ5 (toCap5 n)
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => rfl

private theorem toCap5_minNat : ∀ (a b : Nat), toCap5 (minNat a b) = min5 (toCap5 a) (toCap5 b)
  | 0, b => by
    have h0 : minNat 0 b = 0 := rfl
    rw [h0]
    cases toCap5 b <;> rfl
  | a + 1, 0 => by
    have h0 : minNat (a + 1) 0 = 0 := rfl
    rw [h0]
    cases toCap5 (a + 1) <;> rfl
  | a + 1, b + 1 => by
    rw [← minNat_succ_right a b, toCap5_succ, toCap5_minNat a b, toCap5_succ, toCap5_succ]
    cases toCap5 a <;> cases toCap5 b <;> rfl

private theorem le_of_capVal_le : ∀ {d n : Nat}, d ≤ capVal (toCap5 n) → d ≤ n
  | _, 0, h => h
  | _, 1, h => h
  | _, 2, h => h
  | _, 3, h => h
  | _, 4, h => h
  | _, n + 5, h => Nat.le_trans h (Nat.le_add_left 5 n)

def init5 (k : Cap5) : List Sym → List Cap5
  | [] => [k]
  | _ :: ys => k :: init5 (succ5 k) ys

def revCap : List Cap5 → List Cap5 → List Cap5
  | [], acc => acc
  | x :: xs, acc => revCap xs (x :: acc)

def step5Acc (x : Sym) : List Sym → Cap5 → Cap5 → List Cap5 → List Cap5 → List Cap5
  | [], left, _, _, acc => revCap (left :: acc) []
  | y :: ys, left, diag, up :: rest, acc =>
    match (match symEq x y with | true => diag | false => succ5 (min5 (min5 up left) diag)) with
    | .c0 => step5Acc x ys .c0 up rest (left :: acc)
    | .c1 => step5Acc x ys .c1 up rest (left :: acc)
    | .c2 => step5Acc x ys .c2 up rest (left :: acc)
    | .c3 => step5Acc x ys .c3 up rest (left :: acc)
    | .c4 => step5Acc x ys .c4 up rest (left :: acc)
    | .c5 => step5Acc x ys .c5 up rest (left :: acc)
  | _ :: _, left, _, [], acc => revCap (left :: acc) []

private def stepRow5 (x : Sym) (v : List Sym) : List Cap5 → List Cap5
  | [] => []
  | d :: rest =>
    match succ5 d with
    | .c0 => step5Acc x v .c0 d rest []
    | .c1 => step5Acc x v .c1 d rest []
    | .c2 => step5Acc x v .c2 d rest []
    | .c3 => step5Acc x v .c3 d rest []
    | .c4 => step5Acc x v .c4 d rest []
    | .c5 => step5Acc x v .c5 d rest []

def dp5 : List Sym → List Sym → List Cap5 → List Cap5
  | [], _, row => row
  | x :: xs, v, row => dp5 xs v (stepRow5 x v row)

def lastCap : List Cap5 → Cap5
  | [] => .c0
  | [x] => x
  | _ :: x2 :: xs => lastCap (x2 :: xs)

-- Exact specification invariant for `dp5`:
private def rowOf (a pref : List Sym) : List Sym → List Cap5
  | [] => [toCap5 (lev a pref)]
  | y :: ys => toCap5 (lev a pref) :: rowOf a (y :: pref) ys

private theorem init5_eq_rowOf : ∀ (pref v : List Sym),
    init5 (toCap5 pref.length) v = rowOf [] pref v
  | _, [] => rfl
  | pref, y :: ys => by
    change toCap5 pref.length :: init5 (succ5 (toCap5 pref.length)) ys =
           toCap5 pref.length :: rowOf [] (y :: pref) ys
    rw [← toCap5_succ]
    exact congrArg (toCap5 pref.length :: ·) (init5_eq_rowOf (y :: pref) ys)

private theorem min5_assoc (a b c : Cap5) : min5 (min5 a b) c = min5 a (min5 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem lev_cons_toCap5 (x y : Sym) (a pref : List Sym) :
    (match symEq x y with
     | true => toCap5 (lev a pref)
     | false => succ5 (min5 (min5 (toCap5 (lev a (y :: pref))) (toCap5 (lev (x :: a) pref))) (toCap5 (lev a pref))))
    = toCap5 (lev (x :: a) (y :: pref)) := by
  rw [lev_cons_cons x a y pref]
  cases symEq x y with
  | true => rfl
  | false =>
    rw [min5_assoc, ← toCap5_minNat, ← toCap5_minNat, ← toCap5_succ,
        minNat_succ_right, minNat_succ_right]

private theorem step5Acc_eq (x : Sym) (a : List Sym) :
    ∀ (y : Sym) (ys pref : List Sym) (acc : List Cap5),
      step5Acc x (y :: ys) (toCap5 (lev (x :: a) pref)) (toCap5 (lev a pref)) (rowOf a (y :: pref) ys) acc
      = revCap acc (rowOf (x :: a) pref (y :: ys)) := by
  intro y ys
  induction ys generalizing y with
  | nil =>
    intro pref acc
    change (match (match symEq x y with
            | true => toCap5 (lev a pref)
            | false => succ5 (min5 (min5 (toCap5 (lev a (y :: pref))) (toCap5 (lev (x :: a) pref))) (toCap5 (lev a pref)))) with
      | .c0 => revCap (.c0 :: toCap5 (lev (x :: a) pref) :: acc) []
      | .c1 => revCap (.c1 :: toCap5 (lev (x :: a) pref) :: acc) []
      | .c2 => revCap (.c2 :: toCap5 (lev (x :: a) pref) :: acc) []
      | .c3 => revCap (.c3 :: toCap5 (lev (x :: a) pref) :: acc) []
      | .c4 => revCap (.c4 :: toCap5 (lev (x :: a) pref) :: acc) []
      | .c5 => revCap (.c5 :: toCap5 (lev (x :: a) pref) :: acc) []) =
      revCap acc [toCap5 (lev (x :: a) pref), toCap5 (lev (x :: a) (y :: pref))]
    rw [lev_cons_toCap5 x y a pref]
    cases toCap5 (lev (x :: a) (y :: pref)) <;> rfl
  | cons y2 ys2 ih =>
    intro pref acc
    change (match (match symEq x y with
            | true => toCap5 (lev a pref)
            | false => succ5 (min5 (min5 (toCap5 (lev a (y :: pref))) (toCap5 (lev (x :: a) pref))) (toCap5 (lev a pref)))) with
      | .c0 => step5Acc x (y2 :: ys2) .c0 (toCap5 (lev a (y :: pref))) (rowOf a (y2 :: y :: pref) ys2) (toCap5 (lev (x :: a) pref) :: acc)
      | .c1 => step5Acc x (y2 :: ys2) .c1 (toCap5 (lev a (y :: pref))) (rowOf a (y2 :: y :: pref) ys2) (toCap5 (lev (x :: a) pref) :: acc)
      | .c2 => step5Acc x (y2 :: ys2) .c2 (toCap5 (lev a (y :: pref))) (rowOf a (y2 :: y :: pref) ys2) (toCap5 (lev (x :: a) pref) :: acc)
      | .c3 => step5Acc x (y2 :: ys2) .c3 (toCap5 (lev a (y :: pref))) (rowOf a (y2 :: y :: pref) ys2) (toCap5 (lev (x :: a) pref) :: acc)
      | .c4 => step5Acc x (y2 :: ys2) .c4 (toCap5 (lev a (y :: pref))) (rowOf a (y2 :: y :: pref) ys2) (toCap5 (lev (x :: a) pref) :: acc)
      | .c5 => step5Acc x (y2 :: ys2) .c5 (toCap5 (lev a (y :: pref))) (rowOf a (y2 :: y :: pref) ys2) (toCap5 (lev (x :: a) pref) :: acc)) =
      revCap acc (toCap5 (lev (x :: a) pref) :: rowOf (x :: a) (y :: pref) (y2 :: ys2))
    rw [lev_cons_toCap5 x y a pref]
    have hrec := ih y2 (y :: pref) (toCap5 (lev (x :: a) pref) :: acc)
    cases hc : toCap5 (lev (x :: a) (y :: pref)) <;> (rw [hc] at hrec; exact hrec)

private theorem stepRow5_rowOf (x : Sym) (a v : List Sym) :
    stepRow5 x v (rowOf a [] v) = rowOf (x :: a) [] v := by
  have h1 : succ5 (toCap5 (lev a [])) = toCap5 (lev (x :: a) []) := by
    rw [lev_nil_right, lev_nil_right, ← toCap5_succ]
    rfl
  cases v with
  | nil =>
    change (match succ5 (toCap5 (lev a [])) with
      | .c0 => revCap [.c0] [] | .c1 => revCap [.c1] [] | .c2 => revCap [.c2] []
      | .c3 => revCap [.c3] [] | .c4 => revCap [.c4] [] | .c5 => revCap [.c5] []) = [toCap5 (lev (x :: a) [])]
    rw [h1]
    cases toCap5 (lev (x :: a) []) <;> rfl
  | cons y ys =>
    change (match succ5 (toCap5 (lev a [])) with
      | .c0 => step5Acc x (y :: ys) .c0 (toCap5 (lev a [])) (rowOf a [y] ys) []
      | .c1 => step5Acc x (y :: ys) .c1 (toCap5 (lev a [])) (rowOf a [y] ys) []
      | .c2 => step5Acc x (y :: ys) .c2 (toCap5 (lev a [])) (rowOf a [y] ys) []
      | .c3 => step5Acc x (y :: ys) .c3 (toCap5 (lev a [])) (rowOf a [y] ys) []
      | .c4 => step5Acc x (y :: ys) .c4 (toCap5 (lev a [])) (rowOf a [y] ys) []
      | .c5 => step5Acc x (y :: ys) .c5 (toCap5 (lev a [])) (rowOf a [y] ys) []) = rowOf (x :: a) [] (y :: ys)
    rw [h1]
    have hs := step5Acc_eq x a y ys [] []
    cases hc : toCap5 (lev (x :: a) []) <;> (rw [hc] at hs; exact hs)

private theorem dp5_rowOf : ∀ (u a v : List Sym),
    dp5 u v (rowOf a [] v) = rowOf (List.reverseAux u a) [] v
  | [], _, _ => rfl
  | x :: xs, a, v => by
    change dp5 xs v (stepRow5 x v (rowOf a [] v)) = rowOf (List.reverseAux xs (x :: a)) [] v
    rw [stepRow5_rowOf x a v]
    exact dp5_rowOf xs (x :: a) v

private theorem lastCap_rowOf (a : List Sym) :
    ∀ (pref v : List Sym), lastCap (rowOf a pref v) = toCap5 (lev a (List.reverseAux v pref))
  | _, [] => rfl
  | _, _ :: [] => rfl
  | pref, y1 :: y2 :: ys => lastCap_rowOf a (y1 :: pref) (y2 :: ys)

theorem wfCap5_eq (u v : List Sym) :
    lastCap (dp5 u v (init5 .c0 v)) = toCap5 (lev u.reverse v.reverse) := by
  have hi : init5 .c0 v = rowOf [] [] v := init5_eq_rowOf [] v
  rw [hi, dp5_rowOf u [] v]
  exact lastCap_rowOf (List.reverseAux u []) [] v

-- ===================== Pairwise Distance Check (Zero Axioms) =====================

def pairFar (d : Nat) (u v : List Sym) : Bool :=
  Nat.ble d (capVal (lastCap (dp5 u v (init5 .c0 v))))

private theorem not_succ_le_self : ∀ (n : Nat), n + 1 ≤ n → False
  | 0, h => no_succ_le_zero h
  | n + 1, h => not_succ_le_self n (Nat.le_of_succ_le_succ h)

theorem not_editLe_of_pairFar {d : Nat} (hd : 1 ≤ d) {u v : List Sym}
    (hf : pairFar d u v = true) : ¬ EditLe (d - 1) u v := by
  intro hel
  have helRev : EditLe (d - 1) u.reverse v.reverse := editLe_reverse hel
  have h1 : lev u.reverse v.reverse ≤ d - 1 := lev_le_of_editLe helRev
  have h2 : d ≤ capVal (lastCap (dp5 u v (init5 .c0 v))) := ble_true_le hf
  rw [wfCap5_eq u v] at h2
  have h2' : d ≤ lev u.reverse v.reverse := le_of_capVal_le h2
  have h3 : d ≤ d - 1 := Nat.le_trans h2' h1
  cases d with
  | zero => exact no_succ_le_zero hd
  | succ d' => exact not_succ_le_self d' h3

-- ===================== Alphabet & Length Checks (Zero Axioms) =====================

def symLtQ (q : Nat) (s : Sym) : Bool :=
  Nat.ble (symVal s + 1) q

theorem symLtQ_sound {q : Nat} {s : Sym} (h : symLtQ q s = true) : symVal s < q :=
  ble_true_le h

def wordSymsOk (q : Nat) : List Sym → Bool
  | [] => true
  | s :: ss =>
    match symLtQ q s with
    | true => wordSymsOk q ss
    | false => false

theorem wordSymsOk_sound {q : Nat} : ∀ {w : List Sym}, wordSymsOk q w = true → ∀ s ∈ w, symVal s < q
  | [], _, _, hm => nomatch hm
  | x :: xs, h, s, hm => by
    change (match symLtQ q x with | true => wordSymsOk q xs | false => false) = true at h
    cases hx : symLtQ q x with
    | false => rw [hx] at h; exact Bool.noConfusion h
    | true =>
      rw [hx] at h
      cases hm with
      | head _ => exact symLtQ_sound hx
      | tail _ htail => exact wordSymsOk_sound h s htail

def allFixedOk (q n : Nat) : List (List Sym) → Bool
  | [] => true
  | w :: ws =>
    match Nat.beq w.length n with
    | false => false
    | true =>
      match wordSymsOk q w with
      | false => false
      | true => allFixedOk q n ws

private theorem beq_true_eq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_true_eq (a := a) (b := b) h)

theorem allFixedOk_sound {q n : Nat} :
    ∀ {C : List (List Sym)}, allFixedOk q n C = true →
      ∀ w ∈ C, w.length = n ∧ ∀ s ∈ w, symVal s < q
  | [], _, _, hm => nomatch hm
  | x :: xs, h, w, hm => by
    change (match Nat.beq x.length n with
            | false => false
            | true => (match wordSymsOk q x with | false => false | true => allFixedOk q n xs)) = true at h
    cases hl : Nat.beq x.length n with
    | false => rw [hl] at h; exact Bool.noConfusion h
    | true =>
      rw [hl] at h
      cases hs : wordSymsOk q x with
      | false => rw [hs] at h; exact Bool.noConfusion h
      | true =>
        rw [hs] at h
        cases hm with
        | head _ => exact ⟨beq_true_eq hl, wordSymsOk_sound hs⟩
        | tail _ htail => exact allFixedOk_sound h w htail

def allVarOk (q n : Nat) : List (List Sym) → Bool
  | [] => true
  | w :: ws =>
    match Nat.ble w.length n with
    | false => false
    | true =>
      match wordSymsOk q w with
      | false => false
      | true => allVarOk q n ws

theorem allVarOk_sound {q n : Nat} :
    ∀ {C : List (List Sym)}, allVarOk q n C = true →
      ∀ w ∈ C, w.length ≤ n ∧ ∀ s ∈ w, symVal s < q
  | [], _, _, hm => nomatch hm
  | x :: xs, h, w, hm => by
    change (match Nat.ble x.length n with
            | false => false
            | true => (match wordSymsOk q x with | false => false | true => allVarOk q n xs)) = true at h
    cases hl : Nat.ble x.length n with
    | false => rw [hl] at h; exact Bool.noConfusion h
    | true =>
      rw [hl] at h
      cases hs : wordSymsOk q x with
      | false => rw [hs] at h; exact Bool.noConfusion h
      | true =>
        rw [hs] at h
        cases hm with
        | head _ => exact ⟨ble_true_le hl, wordSymsOk_sound hs⟩
        | tail _ htail => exact allVarOk_sound h w htail

-- ===================== Direct Pairwise Sharded Checker (Zero Axioms) =====================

def farFromAll (d : Nat) (w : List Sym) : List (List Sym) → Bool
  | [] => true
  | v :: vs =>
    match pairFar d w v with
    | true => farFromAll d w vs
    | false => false

theorem farFromAll_sound {d : Nat} (hd : 1 ≤ d) (w : List Sym) :
    ∀ {L : List (List Sym)}, farFromAll d w L = true →
      ∀ (k : Nat) (hk : k < L.length), ¬ EditLe (d - 1) w L[k]
  | [], _, _, hk => False.elim (no_succ_le_zero hk)
  | v :: vs, h, 0, _ => by
    change (match pairFar d w v with | true => farFromAll d w vs | false => false) = true at h
    cases hp : pairFar d w v with
    | false => rw [hp] at h; exact Bool.noConfusion h
    | true => exact not_editLe_of_pairFar hd hp
  | v :: vs, h, k + 1, hk => by
    change (match pairFar d w v with | true => farFromAll d w vs | false => false) = true at h
    cases hp : pairFar d w v with
    | false => rw [hp] at h; exact Bool.noConfusion h
    | true =>
      rw [hp] at h
      exact farFromAll_sound hd w h k (Nat.le_of_succ_le_succ hk)

def allFar (d : Nat) : List (List Sym) → Bool
  | [] => true
  | w :: ws =>
    match farFromAll d w ws with
    | true => allFar d ws
    | false => false

def checkBatch (d : Nat) : Nat → List (List Sym) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | m + 1, w :: ws =>
    match farFromAll d w ws with
    | true => checkBatch d m ws
    | false => false

theorem allFar_of_batch (d : Nat) :
    ∀ (m : Nat) (L : List (List Sym)),
      checkBatch d m L = true → allFar d (L.drop m) = true → allFar d L = true
  | 0, _, _, hd => hd
  | _ + 1, [], _, _ => rfl
  | m + 1, w :: ws, hb, hd => by
    change (match farFromAll d w ws with | true => checkBatch d m ws | false => false) = true at hb
    cases hw : farFromAll d w ws with
    | false => rw [hw] at hb; exact Bool.noConfusion hb
    | true =>
      rw [hw] at hb
      have hrec := allFar_of_batch d m ws hb hd
      change (match farFromAll d w ws with | true => allFar d ws | false => false) = true
      rw [hw, hrec]

private theorem drop_nil : ∀ (n : Nat), ([] : List (List Sym)).drop n = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_drop_drop : ∀ (s m : Nat) (L : List (List Sym)),
    (L.drop s).drop m = L.drop (s + m)
  | 0, m, L => by rw [Nat.zero_add]; rfl
  | s + 1, m, [] => by rw [drop_nil, drop_nil, drop_nil]
  | s + 1, m, _ :: xs => by
    rw [Nat.succ_add]
    exact list_drop_drop s m xs

theorem allFar_step_drop (d s m : Nat) (C : List (List Sym))
    (hb : checkBatch d m (C.drop s) = true)
    (hd : allFar d (C.drop (s + m)) = true) :
    allFar d (C.drop s) = true := by
  rw [← list_drop_drop s m C] at hd
  exact allFar_of_batch d m (C.drop s) hb hd

private theorem allFar_lt_sound {d : Nat} (hd : 1 ≤ d) :
    ∀ {L : List (List Sym)}, allFar d L = true →
      ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length),
        i < j → ¬ EditLe (d - 1) L[i] L[j]
  | [], _, _, _, hi, _, _ => False.elim (no_succ_le_zero hi)
  | _ :: ws, h, 0, 0, _, _, hlt => False.elim (not_succ_le_self 0 hlt)
  | w :: ws, h, 0, j + 1, _, hj, _ => by
    change (match farFromAll d w ws with | true => allFar d ws | false => false) = true at h
    cases hf : farFromAll d w ws with
    | false => rw [hf] at h; exact Bool.noConfusion h
    | true => exact farFromAll_sound hd w hf j (Nat.le_of_succ_le_succ hj)
  | _ :: _, _, i + 1, 0, _, _, hlt => False.elim (no_succ_le_zero hlt)
  | w :: ws, h, i + 1, j + 1, hi, hj, hlt => by
    change (match farFromAll d w ws with | true => allFar d ws | false => false) = true at h
    cases hf : farFromAll d w ws with
    | false => rw [hf] at h; exact Bool.noConfusion h
    | true =>
      rw [hf] at h
      exact allFar_lt_sound hd h i j (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj)
        (Nat.le_of_succ_le_succ hlt)

private theorem nat_trichotomy : ∀ (i j : Nat), i < j ∨ i = j ∨ j < i
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, _ + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le _))
  | _ + 1, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le _)))
  | i + 1, j + 1 =>
    match nat_trichotomy i j with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

theorem allFar_pairwise {d : Nat} (hd : 1 ≤ d) {C : List (List Sym)} (hfar : allFar d C = true) :
    ∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length),
      i ≠ j → ¬ EditLe (d - 1) C[i] C[j] := by
  intro i j hi hj hne
  match nat_trichotomy i j with
  | Or.inl hlt => exact allFar_lt_sound hd hfar i j hi hj hlt
  | Or.inr (Or.inl heq) => exact False.elim (hne heq)
  | Or.inr (Or.inr hgt) =>
    intro hel
    exact allFar_lt_sound hd hfar j i hj hi hgt (editLe_symm hel)

theorem validFixed_of_allFar (q n d m : Nat) (hd : 1 ≤ d) (C : List (List Sym))
    (hlen : C.length = m) (hok : allFixedOk q n C = true) (hfar : allFar d C = true) :
    ValidFixedEditCode q n d m C :=
  ⟨hlen, allFixedOk_sound hok, allFar_pairwise hd hfar⟩

theorem validVar_of_allFar (q n d m : Nat) (hd : 1 ≤ d) (C : List (List Sym))
    (hlen : C.length = m) (hok : allVarOk q n C = true) (hfar : allFar d C = true) :
    ValidVarEditCode q n d m C :=
  ⟨hlen, allVarOk_sound hok, allFar_pairwise hd hfar⟩

-- ===================== S_3 × Z_2 Orbit-Compressed Engine (Zero Axioms) =====================

inductive Perm3 : Type where
  | p012 | p021 | p102 | p120 | p201 | p210

def permFn : Perm3 → Sym → Sym
  | .p012, .s0 => .s0 | .p012, .s1 => .s1 | .p012, .s2 => .s2
  | .p021, .s0 => .s0 | .p021, .s1 => .s2 | .p021, .s2 => .s1
  | .p102, .s0 => .s1 | .p102, .s1 => .s0 | .p102, .s2 => .s2
  | .p120, .s0 => .s1 | .p120, .s1 => .s2 | .p120, .s2 => .s0
  | .p201, .s0 => .s2 | .p201, .s1 => .s0 | .p201, .s2 => .s1
  | .p210, .s0 => .s2 | .p210, .s1 => .s1 | .p210, .s2 => .s0

def permInv : Perm3 → Perm3
  | .p012 => .p012 | .p021 => .p021 | .p102 => .p102
  | .p120 => .p201 | .p201 => .p120 | .p210 => .p210

def permComp : Perm3 → Perm3 → Perm3
  | .p012, q => q
  | .p021, .p012 => .p021 | .p021, .p021 => .p012 | .p021, .p102 => .p201
  | .p021, .p120 => .p210 | .p021, .p201 => .p102 | .p021, .p210 => .p120
  | .p102, .p012 => .p102 | .p102, .p021 => .p120 | .p102, .p102 => .p012
  | .p102, .p120 => .p021 | .p102, .p201 => .p210 | .p102, .p210 => .p201
  | .p120, .p012 => .p120 | .p120, .p021 => .p102 | .p120, .p102 => .p210
  | .p120, .p120 => .p201 | .p120, .p201 => .p012 | .p120, .p210 => .p021
  | .p201, .p012 => .p201 | .p201, .p021 => .p210 | .p201, .p102 => .p021
  | .p201, .p120 => .p012 | .p201, .p201 => .p120 | .p201, .p210 => .p102
  | .p210, .p012 => .p210 | .p210, .p021 => .p201 | .p210, .p102 => .p120
  | .p210, .p120 => .p102 | .p210, .p201 => .p021 | .p210, .p210 => .p012

theorem permFn_inv (p : Perm3) (s : Sym) : permFn (permInv p) (permFn p s) = s := by
  cases p <;> cases s <;> rfl

theorem permFn_comp (p q : Perm3) (s : Sym) : permFn p (permFn q s) = permFn (permComp p q) s := by
  cases p <;> cases q <;> cases s <;> rfl

structure SymOp where
  perm : Perm3
  rev : Bool

def applyOp (g : SymOp) (w : List Sym) : List Sym :=
  let m := w.map (permFn g.perm)
  match g.rev with
  | false => m
  | true => m.reverse

def invOp (g : SymOp) : SymOp :=
  ⟨permInv g.perm, g.rev⟩

def compOp (g h : SymOp) : SymOp :=
  ⟨permComp g.perm h.perm, match g.rev with | false => h.rev | true => !h.rev⟩

private theorem map_map_sym (f g : Sym → Sym) :
    ∀ (w : List Sym), (w.map g).map f = w.map (fun s => f (g s))
  | [] => rfl
  | x :: xs => congrArg (f (g x) :: ·) (map_map_sym f g xs)

private theorem map_id_sym : ∀ (w : List Sym), w.map (fun s => s) = w
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (map_id_sym xs)

private theorem map_ext_sym {f g : Sym → Sym} (h : ∀ s, f s = g s) :
    ∀ (w : List Sym), w.map f = w.map g
  | [] => rfl
  | x :: xs => by rw [List.map_cons, List.map_cons, h x, map_ext_sym h xs]

private theorem revAux_map (f : Sym → Sym) :
    ∀ (a c : List Sym), (List.reverseAux a c).map f = List.reverseAux (a.map f) (c.map f)
  | [], _ => rfl
  | x :: xs, c => revAux_map f xs (x :: c)

private theorem map_reverse_sym (f : Sym → Sym) (w : List Sym) :
    w.reverse.map f = (w.map f).reverse :=
  revAux_map f w []

private theorem revAux_revAux : ∀ (a c : List Sym),
    List.reverseAux (List.reverseAux a c) [] = List.reverseAux c a
  | [], _ => rfl
  | x :: xs, c => revAux_revAux xs (x :: c)

private theorem reverse_reverse_sym (w : List Sym) : w.reverse.reverse = w :=
  revAux_revAux w []

theorem applyOp_comp (g h : SymOp) (w : List Sym) :
    applyOp g (applyOp h w) = applyOp (compOp g h) w := by
  unfold applyOp compOp
  cases hg : g.rev <;> cases hh : h.rev <;> dsimp only []
  · rw [map_map_sym]
    exact map_ext_sym (permFn_comp g.perm h.perm) w
  · rw [map_reverse_sym, map_map_sym]
    exact congrArg List.reverse (map_ext_sym (permFn_comp g.perm h.perm) w)
  · rw [map_map_sym]
    exact congrArg List.reverse (map_ext_sym (permFn_comp g.perm h.perm) w)
  · rw [map_reverse_sym, map_map_sym, reverse_reverse_sym]
    exact map_ext_sym (permFn_comp g.perm h.perm) w

theorem applyOp_inv (g : SymOp) (w : List Sym) :
    applyOp (invOp g) (applyOp g w) = w := by
  unfold applyOp invOp
  cases hg : g.rev <;> dsimp only []
  · rw [map_map_sym]
    have h1 := map_ext_sym (permFn_inv g.perm) w
    rw [h1, map_id_sym]
  · rw [map_reverse_sym, map_map_sym, reverse_reverse_sym]
    have h1 := map_ext_sym (permFn_inv g.perm) w
    rw [h1, map_id_sym]

theorem editLe_applyOp (g : SymOp) {k : Nat} {u v : List Sym} (h : EditLe k u v) :
    EditLe k (applyOp g u) (applyOp g v) := by
  unfold applyOp
  cases g.rev with
  | false => exact editLe_map (permFn g.perm) h
  | true => exact editLe_reverse (editLe_map (permFn g.perm) h)

def allOps : List SymOp := [
  ⟨.p012, false⟩, ⟨.p012, true⟩,
  ⟨.p021, false⟩, ⟨.p021, true⟩,
  ⟨.p102, false⟩, ⟨.p102, true⟩,
  ⟨.p120, false⟩, ⟨.p120, true⟩,
  ⟨.p201, false⟩, ⟨.p201, true⟩,
  ⟨.p210, false⟩, ⟨.p210, true⟩
]

theorem mem_allOps (g : SymOp) : g ∈ allOps := by
  rcases g with ⟨p, r⟩
  cases p <;> cases r <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

def dedupAdd (acc : List (List Sym)) : List (List Sym) → List (List Sym)
  | [] => acc
  | w :: ws =>
    match memWord w acc with
    | true => dedupAdd acc ws
    | false => dedupAdd (acc ++ [w]) ws

def orbitOf (r : List Sym) : List (List Sym) :=
  dedupAdd [] (allOps.map (fun g => applyOp g r))

private theorem mem_append_left {x : List Sym} : ∀ {a b : List (List Sym)}, x ∈ a → x ∈ a ++ b
  | [], _, hm => nomatch hm
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: _, _, List.Mem.tail _ hm => List.Mem.tail _ (mem_append_left hm)

private theorem mem_append_right {x : List Sym} : ∀ (a : List (List Sym)) {b : List (List Sym)}, x ∈ b → x ∈ a ++ b
  | [], _, hm => hm
  | _ :: as, _, hm => List.Mem.tail _ (mem_append_right as hm)

private theorem mem_append_or {x : List Sym} : ∀ {a b : List (List Sym)}, x ∈ a ++ b → x ∈ a ∨ x ∈ b
  | [], _, hm => Or.inr hm
  | _ :: _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: _, _, List.Mem.tail _ hm =>
    match mem_append_or hm with
    | Or.inl h => Or.inl (List.Mem.tail _ h)
    | Or.inr h => Or.inr h

private theorem dedupAdd_mem_of_acc {x : List Sym} :
    ∀ (acc xs : List (List Sym)), x ∈ acc → x ∈ dedupAdd acc xs
  | _, [], hx => hx
  | acc, w :: ws, hx => by
    unfold dedupAdd
    cases memWord w acc with
    | true => exact dedupAdd_mem_of_acc acc ws hx
    | false => exact dedupAdd_mem_of_acc (acc ++ [w]) ws (mem_append_left hx)

private theorem dedupAdd_mem_of_xs {x : List Sym} :
    ∀ (acc xs : List (List Sym)), x ∈ xs → x ∈ dedupAdd acc xs
  | _, [], hm => nomatch hm
  | acc, w :: ws, hm => by
    cases hm with
    | head _ =>
      unfold dedupAdd
      cases hw : memWord x acc with
      | true => exact dedupAdd_mem_of_acc acc ws (memWord_true_mem x hw)
      | false => exact dedupAdd_mem_of_acc (acc ++ [x]) ws (mem_append_right acc (List.Mem.head _))
    | tail _ htail =>
      unfold dedupAdd
      cases memWord w acc with
      | true => exact dedupAdd_mem_of_xs acc ws htail
      | false => exact dedupAdd_mem_of_xs (acc ++ [w]) ws htail

private theorem mem_of_dedupAdd {x : List Sym} :
    ∀ (acc xs : List (List Sym)), x ∈ dedupAdd acc xs → x ∈ acc ∨ x ∈ xs
  | _, [], hx => Or.inl hx
  | acc, w :: ws, hx => by
    unfold dedupAdd at hx
    cases hm : memWord w acc with
    | true =>
      rw [hm] at hx
      match mem_of_dedupAdd acc ws hx with
      | Or.inl h => exact Or.inl h
      | Or.inr h => exact Or.inr (List.Mem.tail _ h)
    | false =>
      rw [hm] at hx
      match mem_of_dedupAdd (acc ++ [w]) ws hx with
      | Or.inl h =>
        match mem_append_or h with
        | Or.inl ha => exact Or.inl ha
        | Or.inr hw =>
          cases hw with
          | head _ => exact Or.inr (List.Mem.head _)
          | tail _ h0 => exact nomatch h0
      | Or.inr h => exact Or.inr (List.Mem.tail _ h)

private theorem mem_map_ops {r : List Sym} {g : SymOp} :
    ∀ {ops : List SymOp}, g ∈ ops → applyOp g r ∈ ops.map (fun h => applyOp h r)
  | [], hm => nomatch hm
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ hm => List.Mem.tail _ (mem_map_ops hm)

private theorem exists_of_mem_map_ops {r w : List Sym} :
    ∀ {ops : List SymOp}, w ∈ ops.map (fun h => applyOp h r) → ∃ g, w = applyOp g r
  | [], hm => nomatch hm
  | g :: _, hm => by
    cases hm with
    | head _ => exact ⟨g, rfl⟩
    | tail _ ht => exact exists_of_mem_map_ops ht

theorem applyOp_mem_orbitOf (r : List Sym) (g : SymOp) : applyOp g r ∈ orbitOf r :=
  dedupAdd_mem_of_xs [] _ (mem_map_ops (mem_allOps g))

theorem orbitOf_exists_op {r w : List Sym} (hw : w ∈ orbitOf r) : ∃ g : SymOp, w = applyOp g r := by
  match mem_of_dedupAdd [] _ hw with
  | Or.inl h0 => exact nomatch h0
  | Or.inr hm => exact exists_of_mem_map_ops hm

theorem orbitOf_closed {r w : List Sym} (g : SymOp) (hw : w ∈ orbitOf r) :
    applyOp g w ∈ orbitOf r := by
  rcases orbitOf_exists_op hw with ⟨h, rfl⟩
  rw [applyOp_comp]
  exact applyOp_mem_orbitOf r (compOp g h)

-- Orbit expansion
def expandOrbits : List (List Sym) → List (List Sym)
  | [] => []
  | r :: rs => orbitOf r ++ expandOrbits rs

-- Boolean check that `r` is far from all `w ∈ L` except when `w = r` (self-orbit check)
def farSelfOrbit (d : Nat) (r : List Sym) : List (List Sym) → Bool
  | [] => true
  | w :: ws =>
    match wordEq r w with
    | true => farSelfOrbit d r ws
    | false =>
      match pairFar d r w with
      | true => farSelfOrbit d r ws
      | false => false

theorem farSelfOrbit_sound {d : Nat} (hd : 1 ≤ d) (r : List Sym) :
    ∀ {L : List (List Sym)}, farSelfOrbit d r L = true →
      ∀ w ∈ L, r ≠ w → ¬ EditLe (d - 1) r w
  | [], _, _, hm, _ => nomatch hm
  | x :: xs, h, w, hm, hne => by
    change (match wordEq r x with
            | true => farSelfOrbit d r xs
            | false => (match pairFar d r x with | true => farSelfOrbit d r xs | false => false)) = true at h
    cases heq : wordEq r x with
    | true =>
      rw [heq] at h
      cases hm with
      | head _ => exact False.elim (hne (wordEq_sound heq))
      | tail _ ht => exact farSelfOrbit_sound hd r h w ht hne
    | false =>
      rw [heq] at h
      cases hf : pairFar d r x with
      | false => rw [hf] at h; exact Bool.noConfusion h
      | true =>
        rw [hf] at h
        cases hm with
        | head _ => exact not_editLe_of_pairFar hd hf
        | tail _ ht => exact farSelfOrbit_sound hd r h w ht hne

-- Boolean check that `r` is far from ALL `w ∈ L`
def farAllList (d : Nat) (r : List Sym) : List (List Sym) → Bool
  | [] => true
  | w :: ws =>
    match pairFar d r w with
    | true => farAllList d r ws
    | false => false

theorem farAllList_sound {d : Nat} (hd : 1 ≤ d) (r : List Sym) :
    ∀ {L : List (List Sym)}, farAllList d r L = true →
      ∀ w ∈ L, ¬ EditLe (d - 1) r w
  | [], _, _, hm => nomatch hm
  | x :: xs, h, w, hm => by
    change (match pairFar d r x with | true => farAllList d r xs | false => false) = true at h
    cases hf : pairFar d r x with
    | false => rw [hf] at h; exact Bool.noConfusion h
    | true =>
      rw [hf] at h
      cases hm with
      | head _ => exact not_editLe_of_pairFar hd hf
      | tail _ ht => exact farAllList_sound hd r h w ht

def farFromOrbits (d : Nat) (r : List Sym) : List (List Sym) → Bool
  | [] => true
  | r2 :: rs =>
    match farAllList d r (orbitOf r2) with
    | true => farFromOrbits d r rs
    | false => false

theorem farFromOrbits_sound {d : Nat} (hd : 1 ≤ d) (r : List Sym) :
    ∀ {rs : List (List Sym)}, farFromOrbits d r rs = true →
      ∀ v ∈ expandOrbits rs, ¬ EditLe (d - 1) r v
  | [], _, _, hm => nomatch hm
  | r2 :: rs, h, v, hm => by
    change (match farAllList d r (orbitOf r2) with | true => farFromOrbits d r rs | false => false) = true at h
    cases hf : farAllList d r (orbitOf r2) with
    | false => rw [hf] at h; exact Bool.noConfusion h
    | true =>
      rw [hf] at h
      match mem_append_or hm with
      | Or.inl hv2 => exact farAllList_sound hd r hf v hv2
      | Or.inr hvs => exact farFromOrbits_sound hd r h v hvs

def allOrbitsFar (d : Nat) : List (List Sym) → Bool
  | [] => true
  | r :: rs =>
    match farSelfOrbit d r (orbitOf r) with
    | false => false
    | true =>
      match farFromOrbits d r rs with
      | false => false
      | true => allOrbitsFar d rs

def checkOrbitBatch (d : Nat) : Nat → List (List Sym) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | m + 1, r :: rs =>
    match farSelfOrbit d r (orbitOf r) with
    | false => false
    | true =>
      match farFromOrbits d r rs with
      | false => false
      | true => checkOrbitBatch d m rs

theorem allOrbitsFar_of_batch (d : Nat) :
    ∀ (m : Nat) (R : List (List Sym)),
      checkOrbitBatch d m R = true → allOrbitsFar d (R.drop m) = true → allOrbitsFar d R = true
  | 0, _, _, hd => hd
  | _ + 1, [], _, _ => rfl
  | m + 1, r :: rs, hb, hd => by
    change (match farSelfOrbit d r (orbitOf r) with
            | false => false
            | true => (match farFromOrbits d r rs with | false => false | true => checkOrbitBatch d m rs)) = true at hb
    cases h1 : farSelfOrbit d r (orbitOf r) with
    | false => rw [h1] at hb; exact Bool.noConfusion hb
    | true =>
      rw [h1] at hb
      cases h2 : farFromOrbits d r rs with
      | false => rw [h2] at hb; exact Bool.noConfusion hb
      | true =>
        rw [h2] at hb
        have hrec := allOrbitsFar_of_batch d m rs hb hd
        change (match farSelfOrbit d r (orbitOf r) with
                | false => false
                | true => (match farFromOrbits d r rs with | false => false | true => allOrbitsFar d rs)) = true
        rw [h1, h2, hrec]

theorem allOrbitsFar_step_drop (d s m : Nat) (R : List (List Sym))
    (hb : checkOrbitBatch d m (R.drop s) = true)
    (hd : allOrbitsFar d (R.drop (s + m)) = true) :
    allOrbitsFar d (R.drop s) = true := by
  rw [← list_drop_drop s m R] at hd
  exact allOrbitsFar_of_batch d m (R.drop s) hb hd

private theorem expandOrbits_closed (g : SymOp) :
    ∀ {R : List (List Sym)} {v : List Sym}, v ∈ expandOrbits R → applyOp g v ∈ expandOrbits R
  | [], _, hv => nomatch hv
  | _ :: _, _, hv =>
    match mem_append_or hv with
    | Or.inl h1 => mem_append_left (orbitOf_closed g h1)
    | Or.inr h2 => mem_append_right _ (expandOrbits_closed g h2)

-- Soundness of `allOrbitsFar`: any two DISTINCT words in `expandOrbits R` are at distance >= d!
theorem allOrbitsFar_distinct_sound {d : Nat} (hd : 1 ≤ d) :
    ∀ {R : List (List Sym)}, allOrbitsFar d R = true →
      ∀ u ∈ expandOrbits R, ∀ v ∈ expandOrbits R, u ≠ v → ¬ EditLe (d - 1) u v
  | [], _, _, hu, _, _, _ => nomatch hu
  | r :: rs, h, u, hu, v, hv, hne => by
    change (match farSelfOrbit d r (orbitOf r) with
            | false => false
            | true => (match farFromOrbits d r rs with | false => false | true => allOrbitsFar d rs)) = true at h
    cases hself : farSelfOrbit d r (orbitOf r) with
    | false => rw [hself] at h; exact Bool.noConfusion h
    | true =>
      rw [hself] at h
      cases hcross : farFromOrbits d r rs with
      | false => rw [hcross] at h; exact Bool.noConfusion h
      | true =>
        rw [hcross] at h
        match mem_append_or hu, mem_append_or hv with
        | Or.inl hur, Or.inl hvr =>
          -- Both in orbitOf r
          rcases orbitOf_exists_op hur with ⟨g, rfl⟩
          intro hel
          have hel' := editLe_applyOp (invOp g) hel
          rw [applyOp_inv] at hel'
          have hv' : applyOp (invOp g) v ∈ orbitOf r := orbitOf_closed (invOp g) hvr
          have hne' : r ≠ applyOp (invOp g) v := by
            intro heq
            apply hne
            have h2 := congrArg (applyOp g) heq
            rw [applyOp_comp] at h2
            -- Use invOp (invOp g) = g
            have hinv : applyOp g (applyOp (invOp g) v) = v := by
              have hi : invOp (invOp g) = g := by
                rcases g with ⟨p, rev⟩
                cases p <;> cases rev <;> rfl
              have h3 := applyOp_inv (invOp g) v
              rw [hi] at h3
              exact h3
            rw [← applyOp_comp, hinv] at h2
            exact h2
          exact farSelfOrbit_sound hd r hself _ hv' hne' hel'
        | Or.inl hur, Or.inr hvs =>
          rcases orbitOf_exists_op hur with ⟨g, rfl⟩
          intro hel
          have hel' := editLe_applyOp (invOp g) hel
          rw [applyOp_inv] at hel'
          exact farFromOrbits_sound hd r hcross _ (expandOrbits_closed (invOp g) hvs) hel'
        | Or.inr hus, Or.inl hvr =>
          rcases orbitOf_exists_op hvr with ⟨g, rfl⟩
          intro hel
          have hels := editLe_symm hel
          have hel' := editLe_applyOp (invOp g) hels
          rw [applyOp_inv] at hel'
          exact farFromOrbits_sound hd r hcross _ (expandOrbits_closed (invOp g) hus) hel'
        | Or.inr hus, Or.inr hvs =>
          exact allOrbitsFar_distinct_sound hd h u hus v hvs hne

-- Algebraic proof that `allOrbitsFar d R = true` implies pairwise distinctness on `expandOrbits R` (NO O(|C|^2) nodupBool needed!)

private def NoDups : List (List Sym) → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ NoDups xs

private theorem noDups_append {a b : List (List Sym)}
    (ha : NoDups a) (hb : NoDups b) (hdisj : ∀ x ∈ a, x ∉ b) : NoDups (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    refine ⟨?_, ih ha.2 (fun y hy => hdisj y (List.Mem.tail _ hy))⟩
    intro hm
    match mem_append_or hm with
    | Or.inl hxs => exact ha.1 hxs
    | Or.inr hxb => exact hdisj x (List.Mem.head _) hxb

private theorem noDups_dedupAdd :
    ∀ (acc xs : List (List Sym)), NoDups acc → NoDups (dedupAdd acc xs)
  | _, [], hacc => hacc
  | acc, w :: ws, hacc => by
    unfold dedupAdd
    cases hm : memWord w acc with
    | true => exact noDups_dedupAdd acc ws hacc
    | false =>
      apply noDups_dedupAdd (acc ++ [w]) ws
      refine noDups_append hacc (And.intro (fun h => nomatch h) True.intro) ?_
      intro x hx hxw
      cases hxw with
      | head _ =>
        have ht := memWord_of_mem w hx
        rw [hm] at ht
        exact Bool.noConfusion ht
      | tail _ h0 => exact nomatch h0

private theorem noDups_orbitOf (r : List Sym) : NoDups (orbitOf r) :=
  noDups_dedupAdd [] _ True.intro

private theorem noDups_expandOrbits {d : Nat} (hd : 1 ≤ d) :
    ∀ {R : List (List Sym)}, allOrbitsFar d R = true → NoDups (expandOrbits R)
  | [], _ => True.intro
  | r :: rs, h => by
    change (match farSelfOrbit d r (orbitOf r) with
            | false => false
            | true => (match farFromOrbits d r rs with | false => false | true => allOrbitsFar d rs)) = true at h
    cases h1 : farSelfOrbit d r (orbitOf r) with
    | false => rw [h1] at h; exact Bool.noConfusion h
    | true =>
      rw [h1] at h
      cases h2 : farFromOrbits d r rs with
      | false => rw [h2] at h; exact Bool.noConfusion h
      | true =>
        rw [h2] at h
        refine noDups_append (noDups_orbitOf r) (noDups_expandOrbits hd h) ?_
        intro x hxr hxrs
        rcases orbitOf_exists_op hxr with ⟨g, rfl⟩
        have hxrs' := expandOrbits_closed (invOp g) hxrs
        rw [applyOp_inv] at hxrs'
        exact farFromOrbits_sound hd r h2 r hxrs' (EditLe.refl (d - 1) r)

private theorem getElem_mem : ∀ {L : List (List Sym)} (i : Nat) (hi : i < L.length), L[i] ∈ L
  | [], _, hi => False.elim (no_succ_le_zero hi)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: _, i + 1, hi => List.Mem.tail _ (getElem_mem i (Nat.le_of_succ_le_succ hi))

private theorem noDups_lt_ne :
    ∀ {L : List (List Sym)}, NoDups L →
      ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i < j → L[i] ≠ L[j]
  | [], _, _, _, hi, _, _ => False.elim (no_succ_le_zero hi)
  | _ :: _, _, 0, 0, _, _, hlt => False.elim (not_succ_le_self 0 hlt)
  | w :: ws, h, 0, j + 1, _, hj, _ => by
    intro heq
    have hj' : j < ws.length := Nat.le_of_succ_le_succ hj
    have hmem : ws[j]'hj' ∈ ws := getElem_mem j hj'
    change w = ws[j]'hj' at heq
    rw [← heq] at hmem
    exact h.1 hmem
  | _ :: _, _, i + 1, 0, _, _, hlt => False.elim (no_succ_le_zero hlt)
  | _ :: ws, h, i + 1, j + 1, hi, hj, hlt =>
    noDups_lt_ne h.2 i j (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj)
      (Nat.le_of_succ_le_succ hlt)

theorem noDups_ne {C : List (List Sym)} (hnd : NoDups C)
    (i j : Nat) (hi : i < C.length) (hj : j < C.length) (hne : i ≠ j) : C[i] ≠ C[j] := by
  match nat_trichotomy i j with
  | Or.inl hlt => exact noDups_lt_ne hnd i j hi hj hlt
  | Or.inr (Or.inl heq) => exact False.elim (hne heq)
  | Or.inr (Or.inr hgt) =>
    intro heq
    exact noDups_lt_ne hnd j i hj hi hgt heq.symm

-- Linear-time list equality check (avoids deep kernel `rfl` stack on 231-word lists)
def listWordEq : List (List Sym) → List (List Sym) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    match wordEq x y with
    | true => listWordEq xs ys
    | false => false

theorem listWordEq_sound : ∀ {a b : List (List Sym)}, listWordEq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    change (match wordEq x y with | true => listWordEq xs ys | false => false) = true at h
    cases hxy : wordEq x y with
    | false => rw [hxy] at h; exact Bool.noConfusion h
    | true =>
      rw [hxy] at h
      rw [wordEq_sound hxy, listWordEq_sound h]

theorem validFixed_of_orbits (q n d m : Nat) (hd : 1 ≤ d)
    (C R : List (List Sym))
    (heq : listWordEq C (expandOrbits R) = true)
    (hlen : C.length = m)
    (hok : allFixedOk q n C = true)
    (hfar : allOrbitsFar d R = true) :
    ValidFixedEditCode q n d m C := by
  have hC : C = expandOrbits R := listWordEq_sound heq
  have hnd : NoDups C := by rw [hC]; exact noDups_expandOrbits hd hfar
  refine ⟨hlen, allFixedOk_sound hok, ?_⟩
  intro i j hi hj hne
  have hmemI : C[i] ∈ expandOrbits R := by rw [← hC]; exact getElem_mem i hi
  have hmemJ : C[j] ∈ expandOrbits R := by rw [← hC]; exact getElem_mem j hj
  exact allOrbitsFar_distinct_sound hd hfar _ hmemI _ hmemJ (noDups_ne hnd i j hi hj hne)

theorem validVar_of_orbits (q n d m : Nat) (hd : 1 ≤ d)
    (C R : List (List Sym))
    (heq : listWordEq C (expandOrbits R) = true)
    (hlen : C.length = m)
    (hok : allVarOk q n C = true)
    (hfar : allOrbitsFar d R = true) :
    ValidVarEditCode q n d m C := by
  have hC : C = expandOrbits R := listWordEq_sound heq
  have hnd : NoDups C := by rw [hC]; exact noDups_expandOrbits hd hfar
  refine ⟨hlen, allVarOk_sound hok, ?_⟩
  intro i j hi hj hne
  have hmemI : C[i] ∈ expandOrbits R := by rw [← hC]; exact getElem_mem i hi
  have hmemJ : C[j] ∈ expandOrbits R := by rw [← hC]; exact getElem_mem j hj
  exact allOrbitsFar_distinct_sound hd hfar _ hmemI _ hmemJ (noDups_ne hnd i j hi hj hne)

end Pilot2BCore
