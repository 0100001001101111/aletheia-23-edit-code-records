import Spec

/-!
Zero-axiom (`[]`) verification engine for Pilot 2C quaternary DNA (`q = 4`)
`S_4 × Z_2` subgroup orbit-compressed edit-distance codes (`A_4`, `A_4 × Z_2`, `S_4^twist`).
Self-contained local helpers (decoupled from Warmup internals for B5 selftest).
-/

namespace Pilot2CCore

open AletheiaSpec

-- ===================== Zero-Axiom Sym, Bool, Nat Helpers =====================

theorem symEq_refl : ∀ (x : Sym), symEq x x = true
  | .s0 => rfl | .s1 => rfl | .s2 => rfl | .s3 => rfl

theorem symEq_eq : ∀ {x y : Sym}, symEq x y = true → x = y
  | .s0, .s0, _ => rfl | .s1, .s1, _ => rfl | .s2, .s2, _ => rfl | .s3, .s3, _ => rfl
  | .s0, .s1, h => Bool.noConfusion h | .s0, .s2, h => Bool.noConfusion h | .s0, .s3, h => Bool.noConfusion h
  | .s1, .s0, h => Bool.noConfusion h | .s1, .s2, h => Bool.noConfusion h | .s1, .s3, h => Bool.noConfusion h
  | .s2, .s0, h => Bool.noConfusion h | .s2, .s1, h => Bool.noConfusion h | .s2, .s3, h => Bool.noConfusion h
  | .s3, .s0, h => Bool.noConfusion h | .s3, .s1, h => Bool.noConfusion h | .s3, .s2, h => Bool.noConfusion h

theorem no_succ_le_zero : ∀ {n : Nat}, n + 1 ≤ 0 → False := fun h => nomatch h

theorem not_succ_le_self : ∀ (n : Nat), n + 1 ≤ n → False
  | 0, h => no_succ_le_zero h
  | n + 1, h => not_succ_le_self n (Nat.le_of_succ_le_succ h)

theorem ble_true_le : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_true_le (a := a) (b := b) h)

theorem ble_false_gt : ∀ {a b : Nat}, Nat.ble a b = false → b + 1 ≤ a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le _)
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_false_gt (a := a) (b := b) h)

theorem beq_true_eq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_true_eq (a := a) (b := b) h)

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

theorem minNat_succ_right (a b : Nat) : minNat a b + 1 = minNat (a + 1) (b + 1) := by
  unfold minNat
  change (match Nat.ble a b with | true => a | false => b) + 1 =
         (match Nat.ble a b with | true => a + 1 | false => b + 1)
  cases Nat.ble a b with
  | true => rfl
  | false => rfl

-- ===================== Local `wfDist` Lower-Bound Soundness (`EditLe k u v → wfDist u v ≤ k`) =====================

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

theorem wfDist_eq_lev (u v : List Sym) : wfDist u v = lev u v := by
  unfold wfDist
  rw [dpRow_eq_levList u v]
  cases v with | nil => rfl | cons _ _ => rfl

private theorem lev_self : ∀ (u : List Sym), lev u u = 0
  | [] => rfl
  | x :: xs => by rw [lev_cons_cons, symEq_refl]; exact lev_self xs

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

theorem wfDist_le_of_editLe : ∀ {k : Nat} {u v : List Sym}, EditLe k u v → wfDist u v ≤ k := by
  intro k u v h
  rw [wfDist_eq_lev]
  induction h with
  | refl _ u => rw [lev_self u]; exact Nat.zero_le _
  | step hs _ ih => exact Nat.le_trans (lev_editStep_le hs _) (Nat.succ_le_succ ih)

-- ===================== EditLe Symmetry & Exact Isometries =====================

private theorem editStep_symm {u w : List Sym} (h : EditStep u w) : EditStep w u := by
  cases h with
  | sub pre suf a b => exact EditStep.sub pre suf b a
  | del pre suf a   => exact EditStep.ins pre suf a
  | ins pre suf a   => exact EditStep.del pre suf a

private theorem editLe_mono {k1 k2 : Nat} {u v : List Sym} (hk : k1 ≤ k2) :
    EditLe k1 u v → EditLe k2 u v := by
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
  | step hs _ ih =>
    have hstep := EditLe.step hs (ih h2)
    rw [Nat.succ_add]
    exact hstep

theorem editLe_symm {k : Nat} {u v : List Sym} (h : EditLe k u v) : EditLe k v u := by
  induction h with
  | refl k u => exact EditLe.refl k u
  | step hs _ ih => exact editLe_trans ih (EditLe.step (editStep_symm hs) (EditLe.refl 0 _))

private theorem append_assoc_sym : ∀ (a b c : List Sym), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => congrArg (x :: ·) (append_assoc_sym xs b c)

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
  | sub pre suf a b => rw [map_append_cons, map_append_cons]; exact EditStep.sub (pre.map p) (suf.map p) (p a) (p b)
  | del pre suf a   => rw [map_append_cons, map_append]; exact EditStep.del (pre.map p) (suf.map p) (p a)
  | ins pre suf a   => rw [map_append, map_append_cons]; exact EditStep.ins (pre.map p) (suf.map p) (p a)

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
    rw [revAux_eq_append xs (x :: c), revAux_eq_append xs [x], append_assoc_sym]
    rfl

private theorem rev_append (a b : List Sym) : (a ++ b).reverse = b.reverse ++ a.reverse := by
  change List.reverseAux (a ++ b) [] = List.reverseAux b [] ++ List.reverseAux a []
  rw [revAux_append, revAux_eq_append]

private theorem rev_append_cons (pre suf : List Sym) (a : Sym) :
    (pre ++ a :: suf).reverse = suf.reverse ++ a :: pre.reverse := by
  have h1 : pre ++ a :: suf = pre ++ ([a] ++ suf) := rfl
  rw [h1, rev_append, rev_append]
  change (suf.reverse ++ [a]) ++ pre.reverse = suf.reverse ++ a :: pre.reverse
  rw [append_assoc_sym]
  rfl

theorem editStep_reverse {u w : List Sym} (h : EditStep u w) : EditStep u.reverse w.reverse := by
  cases h with
  | sub pre suf a b => rw [rev_append_cons, rev_append_cons]; exact EditStep.sub suf.reverse pre.reverse a b
  | del pre suf a   => rw [rev_append_cons, rev_append]; exact EditStep.del suf.reverse pre.reverse a
  | ins pre suf a   => rw [rev_append, rev_append_cons]; exact EditStep.ins suf.reverse pre.reverse a

theorem editLe_reverse {k : Nat} {u v : List Sym} (h : EditLe k u v) : EditLe k u.reverse v.reverse := by
  induction h with
  | refl k u => exact EditLe.refl k u.reverse
  | step hs _ ih => exact EditLe.step (editStep_reverse hs) ih

-- ===================== Fast Decidable Pairwise Checker (Exact `wfDist`) =====================

def farPair (d : Nat) (u v : List Sym) : Bool :=
  Nat.ble d (wfDist u v)

theorem farPair_sound {d : Nat} (hd : 1 ≤ d) {u v : List Sym}
    (hf : farPair d u v = true) : ¬ EditLe (d - 1) u v := by
  intro hel
  have hle : wfDist u v ≤ d - 1 := wfDist_le_of_editLe hel
  have hge : d ≤ wfDist u v := ble_true_le hf
  have hlt : d ≤ d - 1 := Nat.le_trans hge hle
  cases d with
  | zero => exact no_succ_le_zero hd
  | succ d' => exact not_succ_le_self d' hlt

def symLtQ (q : Nat) (s : Sym) : Bool :=
  Nat.ble (symVal s + 1) q

def wordSymsOk (q : Nat) : List Sym → Bool
  | [] => true
  | s :: ss => match symLtQ q s with | true => wordSymsOk q ss | false => false

def allFixedOk (q n : Nat) : List (List Sym) → Bool
  | [] => true
  | w :: ws =>
    match Nat.beq w.length n with
    | false => false
    | true => match wordSymsOk q w with | false => false | true => allFixedOk q n ws

private theorem wordSymsOk_sound {q : Nat} :
    ∀ {w : List Sym}, wordSymsOk q w = true → ∀ s ∈ w, symVal s < q
  | [], _, _, hm => nomatch hm
  | s :: ss, h, x, hm => by
    change (match symLtQ q s with | true => wordSymsOk q ss | false => false) = true at h
    cases hs : symLtQ q s with
    | false => rw [hs] at h; exact Bool.noConfusion h
    | true =>
      rw [hs] at h
      cases hm with
      | head => exact ble_true_le hs
      | tail _ htl => exact wordSymsOk_sound h x htl

theorem allFixedOk_sound {q n : Nat} :
    ∀ {C : List (List Sym)}, allFixedOk q n C = true →
      ∀ w ∈ C, w.length = n ∧ ∀ s ∈ w, symVal s < q
  | [], _, _, hm => nomatch hm
  | w :: ws, h, x, hm => by
    change (match Nat.beq w.length n with
            | false => false
            | true => match wordSymsOk q w with | false => false | true => allFixedOk q n ws) = true at h
    cases hl : Nat.beq w.length n with
    | false => rw [hl] at h; exact Bool.noConfusion h
    | true =>
      rw [hl] at h
      cases hs : wordSymsOk q w with
      | false => rw [hs] at h; exact Bool.noConfusion h
      | true =>
        rw [hs] at h
        cases hm with
        | head => exact ⟨beq_true_eq hl, wordSymsOk_sound hs⟩
        | tail _ htl => exact allFixedOk_sound h x htl

def farFromAll (d : Nat) (u : List Sym) : List (List Sym) → Bool
  | [] => true
  | v :: vs => match farPair d u v with | true => farFromAll d u vs | false => false

def allFar (d : Nat) : List (List Sym) → Bool
  | [] => true
  | w :: ws => match farFromAll d w ws with | true => allFar d ws | false => false

private theorem farFromAll_sound {d : Nat} (hd : 1 ≤ d) (u : List Sym) :
    ∀ {L : List (List Sym)}, farFromAll d u L = true →
      ∀ (j : Nat) (hj : j < L.length), ¬ EditLe (d - 1) u L[j]
  | [], _, _, hj => False.elim (no_succ_le_zero hj)
  | v :: vs, h, 0, _ => by
    change (match farPair d u v with | true => farFromAll d u vs | false => false) = true at h
    cases hf : farPair d u v with
    | false => rw [hf] at h; exact Bool.noConfusion h
    | true => exact farPair_sound hd hf
  | v :: vs, h, j + 1, hj => by
    change (match farPair d u v with | true => farFromAll d u vs | false => false) = true at h
    cases hf : farPair d u v with
    | false => rw [hf] at h; exact Bool.noConfusion h
    | true => rw [hf] at h; exact farFromAll_sound hd u h j (Nat.le_of_succ_le_succ hj)

private theorem allFar_lt_sound {d : Nat} (hd : 1 ≤ d) :
    ∀ {L : List (List Sym)}, allFar d L = true →
      ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length),
        i < j → ¬ EditLe (d - 1) L[i] L[j]
  | [], _, _, _, hi, _, _ => False.elim (no_succ_le_zero hi)
  | _ :: _, _, 0, 0, _, _, hlt => False.elim (not_succ_le_self 0 hlt)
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

-- ===================== Universal S_4 × Z_2 Subgroup Orbit-Compression Engine =====================

structure SymOp where
  f0 : Sym
  f1 : Sym
  f2 : Sym
  f3 : Sym
  rev : Bool

def symOpEq (a b : SymOp) : Bool :=
  match symEq a.f0 b.f0 with
  | false => false
  | true => match symEq a.f1 b.f1 with
    | false => false
    | true => match symEq a.f2 b.f2 with
      | false => false
      | true => match symEq a.f3 b.f3 with
        | false => false
        | true => match a.rev, b.rev with
          | false, false => true
          | false, true => false
          | true, false => false
          | true, true => true

theorem symOpEq_eq {a b : SymOp} (h : symOpEq a b = true) : a = b := by
  cases a with | mk a0 a1 a2 a3 ar =>
  cases b with | mk b0 b1 b2 b3 br =>
  unfold symOpEq at h
  cases h0 : symEq a0 b0 with
  | false => rw [h0] at h; exact Bool.noConfusion h
  | true =>
    rw [h0] at h
    cases h1 : symEq a1 b1 with
    | false => rw [h1] at h; exact Bool.noConfusion h
    | true =>
      rw [h1] at h
      cases h2 : symEq a2 b2 with
      | false => rw [h2] at h; exact Bool.noConfusion h
      | true =>
        rw [h2] at h
        cases h3 : symEq a3 b3 with
        | false => rw [h3] at h; exact Bool.noConfusion h
        | true =>
          rw [h3] at h
          have e0 := symEq_eq h0; have e1 := symEq_eq h1
          have e2 := symEq_eq h2; have e3 := symEq_eq h3
          cases ar <;> cases br
          · rw [e0, e1, e2, e3]
          · exact Bool.noConfusion h
          · exact Bool.noConfusion h
          · rw [e0, e1, e2, e3]

def applyPerm (g : SymOp) : Sym → Sym
  | .s0 => g.f0 | .s1 => g.f1 | .s2 => g.f2 | .s3 => g.f3

def applyOp (g : SymOp) (w : List Sym) : List Sym :=
  let m := w.map (applyPerm g)
  match g.rev with
  | false => m
  | true => m.reverse

def findPre (g : SymOp) (y : Sym) : Sym :=
  match symEq g.f0 y with
  | true => .s0
  | false => match symEq g.f1 y with
    | true => .s1
    | false => match symEq g.f2 y with
      | true => .s2
      | false => .s3

def invOp (g : SymOp) : SymOp :=
  ⟨findPre g .s0, findPre g .s1, findPre g .s2, findPre g .s3, g.rev⟩

def compOp (g h : SymOp) : SymOp :=
  ⟨applyPerm g h.f0, applyPerm g h.f1, applyPerm g h.f2, applyPerm g h.f3,
   match g.rev with | false => h.rev | true => !h.rev⟩

theorem applyPerm_comp (g h : SymOp) (s : Sym) :
    applyPerm g (applyPerm h s) = applyPerm (compOp g h) s := by
  cases s <;> rfl

def isLeftInvOp (g : SymOp) : Bool :=
  match symEq (applyPerm (invOp g) g.f0) .s0 with
  | false => false
  | true => match symEq (applyPerm (invOp g) g.f1) .s1 with
    | false => false
    | true => match symEq (applyPerm (invOp g) g.f2) .s2 with
      | false => false
      | true => symEq (applyPerm (invOp g) g.f3) .s3

theorem applyPerm_inv_of_ok {g : SymOp} (hok : isLeftInvOp g = true) (s : Sym) :
    applyPerm (invOp g) (applyPerm g s) = s := by
  unfold isLeftInvOp at hok
  cases h0 : symEq (applyPerm (invOp g) g.f0) .s0 with
  | false => rw [h0] at hok; exact Bool.noConfusion hok
  | true =>
    rw [h0] at hok
    cases h1 : symEq (applyPerm (invOp g) g.f1) .s1 with
    | false => rw [h1] at hok; exact Bool.noConfusion hok
    | true =>
      rw [h1] at hok
      cases h2 : symEq (applyPerm (invOp g) g.f2) .s2 with
      | false => rw [h2] at hok; exact Bool.noConfusion hok
      | true =>
        rw [h2] at hok
        cases s with
        | s0 => exact symEq_eq h0
        | s1 => exact symEq_eq h1
        | s2 => exact symEq_eq h2
        | s3 => exact symEq_eq hok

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
    w.reverse.map f = (w.map f).reverse := revAux_map f w []

private theorem reverse_reverse_sym (w : List Sym) : w.reverse.reverse = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change (List.reverseAux xs [x]).reverse = x :: xs
    rw [revAux_eq_append xs [x], rev_append]
    change [x] ++ xs.reverse.reverse = x :: xs
    rw [ih]
    rfl

theorem applyOp_inv_of_ok {g : SymOp} (hok : isLeftInvOp g = true) (w : List Sym) :
    applyOp (invOp g) (applyOp g w) = w := by
  unfold applyOp invOp
  cases hg : g.rev with
  | false =>
    change (w.map (applyPerm g)).map (applyPerm (invOp g)) = w
    rw [map_map_sym, map_ext_sym (applyPerm_inv_of_ok hok), map_id_sym]
  | true =>
    change ((w.map (applyPerm g)).reverse.map (applyPerm (invOp g))).reverse = w
    rw [map_reverse_sym, reverse_reverse_sym, map_map_sym, map_ext_sym (applyPerm_inv_of_ok hok), map_id_sym]

theorem applyOp_comp (g h : SymOp) (w : List Sym) :
    applyOp g (applyOp h w) = applyOp (compOp g h) w := by
  unfold applyOp compOp
  cases hg : g.rev <;> cases hh : h.rev
  · change (w.map (applyPerm h)).map (applyPerm g) = w.map (applyPerm (compOp g h))
    rw [map_map_sym, map_ext_sym (applyPerm_comp g h)]
  · change (w.map (applyPerm h)).reverse.map (applyPerm g) = (w.map (applyPerm (compOp g h))).reverse
    rw [map_reverse_sym, map_map_sym, map_ext_sym (applyPerm_comp g h)]
  · change ((w.map (applyPerm h)).map (applyPerm g)).reverse = (w.map (applyPerm (compOp g h))).reverse
    rw [map_map_sym, map_ext_sym (applyPerm_comp g h)]
  · change ((w.map (applyPerm h)).reverse.map (applyPerm g)).reverse = w.map (applyPerm (compOp g h))
    rw [map_reverse_sym, reverse_reverse_sym, map_map_sym, map_ext_sym (applyPerm_comp g h)]

theorem editLe_applyOp (g : SymOp) {k : Nat} {u v : List Sym} (h : EditLe k u v) :
    EditLe k (applyOp g u) (applyOp g v) := by
  unfold applyOp
  cases g.rev with
  | false => exact editLe_map (applyPerm g) h
  | true => exact editLe_reverse (editLe_map (applyPerm g) h)

-- ===================== Subgroup Definitions (`A_4`, `A_4 × Z_2`, `S_4^twist`) =====================

inductive GroupTag : Type where
  | a4 : GroupTag
  | a4r : GroupTag
  | s4t : GroupTag

def opsA4 : List SymOp := [
  ⟨.s0, .s1, .s2, .s3, false⟩,
  ⟨.s0, .s2, .s3, .s1, false⟩,
  ⟨.s0, .s3, .s1, .s2, false⟩,
  ⟨.s1, .s0, .s3, .s2, false⟩,
  ⟨.s1, .s2, .s0, .s3, false⟩,
  ⟨.s1, .s3, .s2, .s0, false⟩,
  ⟨.s2, .s0, .s1, .s3, false⟩,
  ⟨.s2, .s1, .s3, .s0, false⟩,
  ⟨.s2, .s3, .s0, .s1, false⟩,
  ⟨.s3, .s0, .s2, .s1, false⟩,
  ⟨.s3, .s1, .s0, .s2, false⟩,
  ⟨.s3, .s2, .s1, .s0, false⟩
]

def opsA4R : List SymOp := [
  ⟨.s0, .s1, .s2, .s3, false⟩, ⟨.s0, .s1, .s2, .s3, true⟩,
  ⟨.s0, .s2, .s3, .s1, false⟩, ⟨.s0, .s2, .s3, .s1, true⟩,
  ⟨.s0, .s3, .s1, .s2, false⟩, ⟨.s0, .s3, .s1, .s2, true⟩,
  ⟨.s1, .s0, .s3, .s2, false⟩, ⟨.s1, .s0, .s3, .s2, true⟩,
  ⟨.s1, .s2, .s0, .s3, false⟩, ⟨.s1, .s2, .s0, .s3, true⟩,
  ⟨.s1, .s3, .s2, .s0, false⟩, ⟨.s1, .s3, .s2, .s0, true⟩,
  ⟨.s2, .s0, .s1, .s3, false⟩, ⟨.s2, .s0, .s1, .s3, true⟩,
  ⟨.s2, .s1, .s3, .s0, false⟩, ⟨.s2, .s1, .s3, .s0, true⟩,
  ⟨.s2, .s3, .s0, .s1, false⟩, ⟨.s2, .s3, .s0, .s1, true⟩,
  ⟨.s3, .s0, .s2, .s1, false⟩, ⟨.s3, .s0, .s2, .s1, true⟩,
  ⟨.s3, .s1, .s0, .s2, false⟩, ⟨.s3, .s1, .s0, .s2, true⟩,
  ⟨.s3, .s2, .s1, .s0, false⟩, ⟨.s3, .s2, .s1, .s0, true⟩
]

def opsS4T : List SymOp := [
  ⟨.s0, .s1, .s2, .s3, false⟩, ⟨.s0, .s1, .s3, .s2, true⟩,
  ⟨.s0, .s2, .s1, .s3, true⟩,  ⟨.s0, .s2, .s3, .s1, false⟩,
  ⟨.s0, .s3, .s1, .s2, false⟩, ⟨.s0, .s3, .s2, .s1, true⟩,
  ⟨.s1, .s0, .s2, .s3, true⟩,  ⟨.s1, .s0, .s3, .s2, false⟩,
  ⟨.s1, .s2, .s0, .s3, false⟩, ⟨.s1, .s2, .s3, .s0, true⟩,
  ⟨.s1, .s3, .s0, .s2, true⟩,  ⟨.s1, .s3, .s2, .s0, false⟩,
  ⟨.s2, .s0, .s1, .s3, false⟩, ⟨.s2, .s0, .s3, .s1, true⟩,
  ⟨.s2, .s1, .s0, .s3, true⟩,  ⟨.s2, .s1, .s3, .s0, false⟩,
  ⟨.s2, .s3, .s0, .s1, false⟩, ⟨.s2, .s3, .s1, .s0, true⟩,
  ⟨.s3, .s0, .s1, .s2, true⟩,  ⟨.s3, .s0, .s2, .s1, false⟩,
  ⟨.s3, .s1, .s0, .s2, false⟩, ⟨.s3, .s1, .s2, .s0, true⟩,
  ⟨.s3, .s2, .s0, .s1, true⟩,  ⟨.s3, .s2, .s1, .s0, false⟩
]

def groupOps : GroupTag → List SymOp
  | .a4 => opsA4
  | .a4r => opsA4R
  | .s4t => opsS4T

def opInList (x : SymOp) : List SymOp → Bool
  | [] => false
  | y :: ys => match symOpEq x y with | true => true | false => opInList x ys

private theorem opInList_sound {x : SymOp} : ∀ {L : List SymOp}, opInList x L = true → x ∈ L
  | [], h => Bool.noConfusion h
  | y :: ys, h => by
    change (match symOpEq x y with | true => true | false => opInList x ys) = true at h
    cases heq : symOpEq x y with
    | true => rw [symOpEq_eq heq]; exact List.Mem.head _
    | false => rw [heq] at h; exact List.Mem.tail _ (opInList_sound h)

def allOpsInvOk : List SymOp → Bool
  | [] => true
  | g :: gs => match isLeftInvOp g with | true => allOpsInvOk gs | false => false

def closedInv (G : List SymOp) : List SymOp → Bool
  | [] => true
  | g :: gs => match opInList (invOp g) G with | true => closedInv G gs | false => false

def closedCompRow (G : List SymOp) (g : SymOp) : List SymOp → Bool
  | [] => true
  | h :: hs => match opInList (compOp g h) G with | true => closedCompRow G g hs | false => false

def closedComp (G : List SymOp) : List SymOp → Bool
  | [] => true
  | g :: gs => match closedCompRow G g G with | true => closedComp G gs | false => false

private theorem allOpsInvOk_sound : ∀ {L : List SymOp}, allOpsInvOk L = true → ∀ g ∈ L, isLeftInvOp g = true
  | [], _, _, hm => nomatch hm
  | g :: gs, h, x, hm => by
    change (match isLeftInvOp g with | true => allOpsInvOk gs | false => false) = true at h
    cases hg : isLeftInvOp g with
    | false => rw [hg] at h; exact Bool.noConfusion h
    | true =>
      rw [hg] at h
      cases hm with
      | head => exact hg
      | tail _ htl => exact allOpsInvOk_sound h x htl

private theorem closedInv_sound (G : List SymOp) :
    ∀ {L : List SymOp}, closedInv G L = true → ∀ g ∈ L, invOp g ∈ G
  | [], _, _, hm => nomatch hm
  | g :: gs, h, x, hm => by
    change (match opInList (invOp g) G with | true => closedInv G gs | false => false) = true at h
    cases hg : opInList (invOp g) G with
    | false => rw [hg] at h; exact Bool.noConfusion h
    | true =>
      rw [hg] at h
      cases hm with
      | head => exact opInList_sound hg
      | tail _ htl => exact closedInv_sound G h x htl

private theorem closedCompRow_sound (G : List SymOp) (g : SymOp) :
    ∀ {L : List SymOp}, closedCompRow G g L = true → ∀ h ∈ L, compOp g h ∈ G
  | [], _, _, hm => nomatch hm
  | h :: hs, hc, x, hm => by
    change (match opInList (compOp g h) G with | true => closedCompRow G g hs | false => false) = true at hc
    cases hgh : opInList (compOp g h) G with
    | false => rw [hgh] at hc; exact Bool.noConfusion hc
    | true =>
      rw [hgh] at hc
      cases hm with
      | head => exact opInList_sound hgh
      | tail _ htl => exact closedCompRow_sound G g hc x htl

private theorem closedComp_sound (G : List SymOp) :
    ∀ {L : List SymOp}, closedComp G L = true → ∀ g ∈ L, ∀ h ∈ G, compOp g h ∈ G
  | [], _, _, hm => nomatch hm
  | g :: gs, hc, x, hm => by
    change (match closedCompRow G g G with | true => closedComp G gs | false => false) = true at hc
    cases hr : closedCompRow G g G with
    | false => rw [hr] at hc; exact Bool.noConfusion hc
    | true =>
      rw [hr] at hc
      cases hm with
      | head => exact closedCompRow_sound G g hr
      | tail _ htl => exact closedComp_sound G hc x htl

theorem groupOps_inv_ok (gt : GroupTag) : ∀ g ∈ groupOps gt, isLeftInvOp g = true := by
  cases gt with
  | a4  => exact allOpsInvOk_sound (L := opsA4) rfl
  | a4r => exact allOpsInvOk_sound (L := opsA4R) rfl
  | s4t => exact allOpsInvOk_sound (L := opsS4T) rfl

theorem groupOps_closed_inv (gt : GroupTag) : ∀ g ∈ groupOps gt, invOp g ∈ groupOps gt := by
  cases gt with
  | a4  => exact closedInv_sound opsA4 (L := opsA4) rfl
  | a4r => exact closedInv_sound opsA4R (L := opsA4R) rfl
  | s4t => exact closedInv_sound opsS4T (L := opsS4T) rfl

theorem groupOps_closed_comp (gt : GroupTag) : ∀ g ∈ groupOps gt, ∀ h ∈ groupOps gt, compOp g h ∈ groupOps gt := by
  cases gt with
  | a4  => exact closedComp_sound opsA4 (L := opsA4) rfl
  | a4r => exact closedComp_sound opsA4R (L := opsA4R) rfl
  | s4t => exact closedComp_sound opsS4T (L := opsS4T) rfl

-- ===================== Word Equality, Orbit Expansion, & Orbit-Compressed Soundness =====================

def wordEq : List Sym → List Sym → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: xs, b :: ys => match symEq a b with | true => wordEq xs ys | false => false

theorem wordEq_refl : ∀ (w : List Sym), wordEq w w = true
  | [] => rfl
  | x :: xs => by
    change (match symEq x x with | true => wordEq xs xs | false => false) = true
    rw [symEq_refl x, wordEq_refl xs]

theorem wordEq_eq : ∀ {u v : List Sym}, wordEq u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: xs, b :: ys, h => by
    change (match symEq a b with | true => wordEq xs ys | false => false) = true at h
    cases hab : symEq a b with
    | false => rw [hab] at h; exact Bool.noConfusion h
    | true => rw [hab] at h; rw [symEq_eq hab, wordEq_eq h]

theorem wordEq_false_ne {u v : List Sym} (h : wordEq u v = false) : u ≠ v := by
  intro heq; rw [heq, wordEq_refl v] at h; exact Bool.noConfusion h

def listWordEq : List (List Sym) → List (List Sym) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: xs, b :: ys => match wordEq a b with | true => listWordEq xs ys | false => false

theorem listWordEq_sound : ∀ {A B : List (List Sym)}, listWordEq A B = true → A = B
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: xs, b :: ys, h => by
    change (match wordEq a b with | true => listWordEq xs ys | false => false) = true at h
    cases hab : wordEq a b with
    | false => rw [hab] at h; exact Bool.noConfusion h
    | true => rw [hab] at h; rw [wordEq_eq hab, listWordEq_sound h]

def wordIn (w : List Sym) : List (List Sym) → Bool
  | [] => false
  | x :: xs => match wordEq w x with | true => true | false => wordIn w xs

private theorem wordIn_true_mem {w : List Sym} : ∀ {L : List (List Sym)}, wordIn w L = true → w ∈ L
  | [], h => Bool.noConfusion h
  | x :: xs, h => by
    change (match wordEq w x with | true => true | false => wordIn w xs) = true at h
    cases hwx : wordEq w x with
    | true => rw [wordEq_eq hwx]; exact List.Mem.head _
    | false => rw [hwx] at h; exact List.Mem.tail _ (wordIn_true_mem h)

private theorem wordIn_false_not_mem {w : List Sym} : ∀ {L : List (List Sym)}, wordIn w L = false → w ∉ L
  | [], _, hm => nomatch hm
  | x :: xs, h, hm => by
    change (match wordEq w x with | true => true | false => wordIn w xs) = false at h
    cases hwx : wordEq w x with
    | true => rw [hwx] at h; exact Bool.noConfusion h
    | false =>
      rw [hwx] at h
      cases hm with
      | head => exact wordEq_false_ne hwx rfl
      | tail _ htl => exact wordIn_false_not_mem h htl

def dedupAcc (acc : List (List Sym)) : List (List Sym) → List (List Sym)
  | [] => acc.reverse
  | x :: xs =>
    match wordIn x acc with
    | true => dedupAcc acc xs
    | false => dedupAcc (x :: acc) xs

def orbitOf (gt : GroupTag) (w : List Sym) : List (List Sym) :=
  dedupAcc [] ((groupOps gt).map (fun g => applyOp g w))

def expandOrbits (gt : GroupTag) : List (List Sym) → List (List Sym)
  | [] => []
  | r :: rs => orbitOf gt r ++ expandOrbits gt rs

private theorem revAux_mem_iff {x : List Sym} :
    ∀ (a c : List (List Sym)), x ∈ List.reverseAux a c ↔ x ∈ a ∨ x ∈ c
  | [], _ => ⟨fun h => Or.inr h, (fun h => match h with | Or.inl hm => nomatch hm | Or.inr hm => hm)⟩
  | y :: ys, c =>
    let ih := revAux_mem_iff ys (y :: c)
    ⟨(fun h =>
      match ih.mp h with
      | Or.inl hys => Or.inl (List.Mem.tail _ hys)
      | Or.inr (List.Mem.head _) => Or.inl (List.Mem.head _)
      | Or.inr (List.Mem.tail _ hc) => Or.inr hc),
     (fun h =>
      ih.mpr (match h with
      | Or.inl (List.Mem.head _) => Or.inr (List.Mem.head _)
      | Or.inl (List.Mem.tail _ hys) => Or.inl hys
      | Or.inr hc => Or.inr (List.Mem.tail _ hc)))⟩

private theorem mem_reverse_iff {x : List Sym} (L : List (List Sym)) :
    x ∈ L.reverse ↔ x ∈ L :=
  let h0 := revAux_mem_iff (x := x) L []
  ⟨(fun h => match h0.mp h with | Or.inl hl => hl | Or.inr hn => nomatch hn),
   (fun h => h0.mpr (Or.inl h))⟩

private theorem dedupAcc_mem_iff {x : List Sym} :
    ∀ (acc xs : List (List Sym)), x ∈ dedupAcc acc xs ↔ x ∈ acc ∨ x ∈ xs
  | acc, [] =>
    let hr := mem_reverse_iff (x := x) acc
    ⟨(fun h => Or.inl (hr.mp h)),
     (fun h => hr.mpr (match h with | Or.inl ha => ha | Or.inr hn => nomatch hn))⟩
  | acc, y :: ys => by
    unfold dedupAcc
    cases hwy : wordIn y acc with
    | true =>
      have ih := dedupAcc_mem_iff (x := x) acc ys
      exact ⟨(fun h =>
        match ih.mp h with
        | Or.inl ha => Or.inl ha
        | Or.inr hys => Or.inr (List.Mem.tail _ hys)),
       (fun h =>
        ih.mpr (match h with
        | Or.inl ha => Or.inl ha
        | Or.inr (List.Mem.head _) => Or.inl (wordIn_true_mem hwy)
        | Or.inr (List.Mem.tail _ hys) => Or.inr hys))⟩
    | false =>
      have ih := dedupAcc_mem_iff (x := x) (y :: acc) ys
      exact ⟨(fun h =>
        match ih.mp h with
        | Or.inl (List.Mem.head _) => Or.inr (List.Mem.head _)
        | Or.inl (List.Mem.tail _ ha) => Or.inl ha
        | Or.inr hys => Or.inr (List.Mem.tail _ hys)),
       (fun h =>
        ih.mpr (match h with
        | Or.inl ha => Or.inl (List.Mem.tail _ ha)
        | Or.inr (List.Mem.head _) => Or.inl (List.Mem.head _)
        | Or.inr (List.Mem.tail _ hys) => Or.inr hys))⟩

private theorem mem_map_symop {w : List Sym} {x : List Sym} :
    ∀ {L : List SymOp}, x ∈ L.map (fun g => applyOp g w) ↔ ∃ g ∈ L, applyOp g w = x
  | [] => ⟨(fun h => nomatch h), (fun ⟨_, hg, _⟩ => nomatch hg)⟩
  | g :: gs => by
    change x ∈ applyOp g w :: gs.map (fun g' => applyOp g' w) ↔ ∃ g' ∈ g :: gs, applyOp g' w = x
    constructor
    · intro h
      cases h with
      | head => exact ⟨g, List.Mem.head _, rfl⟩
      | tail _ htl =>
        rcases (mem_map_symop.mp htl) with ⟨g', hg', heq⟩
        exact ⟨g', List.Mem.tail _ hg', heq⟩
    · intro ⟨g', hg', heq⟩
      cases hg' with
      | head => rw [heq]; exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (mem_map_symop.mpr ⟨g', htl, heq⟩)

theorem orbitOf_mem_iff (gt : GroupTag) (r x : List Sym) :
    x ∈ orbitOf gt r ↔ ∃ g ∈ groupOps gt, applyOp g r = x :=
  let hd := dedupAcc_mem_iff (x := x) [] ((groupOps gt).map (fun g => applyOp g r))
  ⟨(fun h =>
    match hd.mp h with
    | Or.inl hn => nomatch hn
    | Or.inr hm => mem_map_symop.mp hm),
   (fun h => hd.mpr (Or.inr (mem_map_symop.mpr h)))⟩

-- Pairwise distinctness (`NoDup`) of `orbitOf gt r`
private def NoDup : List (List Sym) → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

private theorem noDup_revAux :
    ∀ {a c : List (List Sym)}, NoDup a → NoDup c → (∀ x, x ∈ a → x ∉ c) → NoDup (List.reverseAux a c)
  | [], _, _, hc, _ => hc
  | y :: ys, c, ⟨hny, hnd⟩, hc, hdisj =>
    noDup_revAux (a := ys) (c := y :: c) hnd ⟨hdisj y (List.Mem.head _), hc⟩ fun x hxs hxc =>
      match hxc with
      | List.Mem.head _ => hny hxs
      | List.Mem.tail _ hc' => hdisj x (List.Mem.tail _ hxs) hc'

private theorem noDup_dedupAcc :
    ∀ {acc xs : List (List Sym)}, NoDup acc → NoDup (dedupAcc acc xs)
  | acc, [], hacc => noDup_revAux hacc trivial (fun _ _ hn => nomatch hn)
  | acc, y :: ys, hacc => by
    unfold dedupAcc
    cases hwy : wordIn y acc with
    | true => exact noDup_dedupAcc hacc
    | false => exact noDup_dedupAcc (acc := y :: acc) ⟨wordIn_false_not_mem hwy, hacc⟩

private theorem noDup_orbitOf (gt : GroupTag) (r : List Sym) : NoDup (orbitOf gt r) :=
  noDup_dedupAcc trivial

private theorem getElem_mem {L : List (List Sym)} :
    ∀ (i : Nat) (hi : i < L.length), L[i] ∈ L := by
  induction L with
  | nil => intro i hi; exact False.elim (no_succ_le_zero hi)
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => exact List.Mem.head _
    | succ i' => exact List.Mem.tail _ (ih i' (Nat.le_of_succ_le_succ hi))

private theorem noDup_ne_of_lt :
    ∀ {L : List (List Sym)}, NoDup L →
      ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i < j → L[i] ≠ L[j]
  | [], _, _, _, hi, _, _ => False.elim (no_succ_le_zero hi)
  | _ :: _, _, 0, 0, _, _, hlt => False.elim (not_succ_le_self 0 hlt)
  | x :: xs, ⟨hnx, _⟩, 0, j + 1, _, hj, _ => fun heq => by
    have hm : xs[j]'(Nat.le_of_succ_le_succ hj) ∈ xs := getElem_mem j (Nat.le_of_succ_le_succ hj)
    have heq' : x = xs[j]'(Nat.le_of_succ_le_succ hj) := heq
    rw [← heq'] at hm
    exact hnx hm
  | _ :: _, _, i + 1, 0, _, _, hlt => False.elim (no_succ_le_zero hlt)
  | _ :: xs, ⟨_, hnd⟩, i + 1, j + 1, hi, hj, hlt =>
    noDup_ne_of_lt hnd i j (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hlt)

private theorem noDup_ne {L : List (List Sym)} (hnd : NoDup L)
    (i j : Nat) (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) : L[i] ≠ L[j] := by
  match nat_trichotomy i j with
  | Or.inl hlt => exact noDup_ne_of_lt hnd i j hi hj hlt
  | Or.inr (Or.inl heq) => exact False.elim (hne heq)
  | Or.inr (Or.inr hgt) => intro heq; exact noDup_ne_of_lt hnd j i hj hi hgt heq.symm

-- Orbit-level distance checks
def farFromOther (d : Nat) (r : List Sym) : List (List Sym) → Bool
  | [] => true
  | y :: ys =>
    match wordEq r y with
    | true => farFromOther d r ys
    | false => match farPair d r y with | true => farFromOther d r ys | false => false

def orbitSelfFar (gt : GroupTag) (d : Nat) (r : List Sym) : Bool :=
  farFromOther d r (orbitOf gt r)

def farFromMem (d : Nat) (r : List Sym) : List (List Sym) → Bool
  | [] => true
  | y :: ys => match farPair d r y with | true => farFromMem d r ys | false => false

def orbitCrossFar (gt : GroupTag) (d : Nat) (r1 r2 : List Sym) : Bool :=
  farFromMem d r1 (orbitOf gt r2)

def orbitFarFromAll (gt : GroupTag) (d : Nat) (r : List Sym) : List (List Sym) → Bool
  | [] => true
  | r2 :: rs => match orbitCrossFar gt d r r2 with | true => orbitFarFromAll gt d r rs | false => false

def allOrbitsFar (gt : GroupTag) (d : Nat) : List (List Sym) → Bool
  | [] => true
  | r :: rs =>
    match orbitSelfFar gt d r with
    | false => false
    | true => match orbitFarFromAll gt d r rs with | true => allOrbitsFar gt d rs | false => false

def checkOrbitBatch (gt : GroupTag) (d : Nat) : Nat → List (List Sym) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | m + 1, r :: rs =>
    match orbitSelfFar gt d r with
    | false => false
    | true => match orbitFarFromAll gt d r rs with
      | true => checkOrbitBatch gt d m rs
      | false => false

theorem allOrbitsFar_of_batch (gt : GroupTag) (d : Nat) :
    ∀ (m : Nat) (R : List (List Sym)),
      checkOrbitBatch gt d m R = true → allOrbitsFar gt d (R.drop m) = true → allOrbitsFar gt d R = true
  | 0, _, _, hd => hd
  | _ + 1, [], _, _ => rfl
  | m + 1, r :: rs, hb, hd => by
    change (match orbitSelfFar gt d r with
            | false => false
            | true => match orbitFarFromAll gt d r rs with
              | true => checkOrbitBatch gt d m rs | false => false) = true at hb
    cases hs : orbitSelfFar gt d r with
    | false => rw [hs] at hb; exact Bool.noConfusion hb
    | true =>
      rw [hs] at hb
      cases hf : orbitFarFromAll gt d r rs with
      | false => rw [hf] at hb; exact Bool.noConfusion hb
      | true =>
        rw [hf] at hb
        have hrec := allOrbitsFar_of_batch gt d m rs hb hd
        change (match orbitSelfFar gt d r with
                | false => false
                | true => match orbitFarFromAll gt d r rs with
                  | true => allOrbitsFar gt d rs | false => false) = true
        rw [hs, hf, hrec]

private theorem drop_nil : ∀ (n : Nat), ([] : List (List Sym)).drop n = []
  | 0 => rfl | _ + 1 => rfl

private theorem list_drop_drop : ∀ (s m : Nat) (L : List (List Sym)), (L.drop s).drop m = L.drop (s + m)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | s + 1, m, [] => by rw [drop_nil, drop_nil, drop_nil]
  | s + 1, m, _ :: xs => by rw [Nat.succ_add]; exact list_drop_drop s m xs

theorem allOrbitsFar_step_drop (gt : GroupTag) (d s m : Nat) (R : List (List Sym))
    (hb : checkOrbitBatch gt d m (R.drop s) = true)
    (hd : allOrbitsFar gt d (R.drop (s + m)) = true) :
    allOrbitsFar gt d (R.drop s) = true := by
  rw [← list_drop_drop s m R] at hd
  exact allOrbitsFar_of_batch gt d m (R.drop s) hb hd

private theorem farFromOther_sound {d : Nat} (hd : 1 ≤ d) (r : List Sym) :
    ∀ {L : List (List Sym)}, farFromOther d r L = true →
      ∀ y ∈ L, r ≠ y → ¬ EditLe (d - 1) r y
  | [], _, _, hm, _ => nomatch hm
  | y :: ys, h, z, hm, hne => by
    change (match wordEq r y with
            | true => farFromOther d r ys
            | false => match farPair d r y with | true => farFromOther d r ys | false => false) = true at h
    cases hwe : wordEq r y with
    | true =>
      rw [hwe] at h
      cases hm with
      | head => exact False.elim (hne (wordEq_eq hwe))
      | tail _ htl => exact farFromOther_sound hd r h z htl hne
    | false =>
      rw [hwe] at h
      cases hf : farPair d r y with
      | false => rw [hf] at h; exact Bool.noConfusion h
      | true =>
        rw [hf] at h
        cases hm with
        | head => exact farPair_sound hd hf
        | tail _ htl => exact farFromOther_sound hd r h z htl hne

private theorem farFromMem_sound {d : Nat} (hd : 1 ≤ d) (r : List Sym) :
    ∀ {L : List (List Sym)}, farFromMem d r L = true →
      ∀ y ∈ L, ¬ EditLe (d - 1) r y
  | [], _, _, hm => nomatch hm
  | y :: ys, h, z, hm => by
    change (match farPair d r y with | true => farFromMem d r ys | false => false) = true at h
    cases hf : farPair d r y with
    | false => rw [hf] at h; exact Bool.noConfusion h
    | true =>
      rw [hf] at h
      cases hm with
      | head => exact farPair_sound hd hf
      | tail _ htl => exact farFromMem_sound hd r h z htl

private theorem orbitSelf_sound {gt : GroupTag} {d : Nat} (hd : 1 ≤ d) {r : List Sym}
    (hs : orbitSelfFar gt d r = true) {x y : List Sym}
    (hx : x ∈ orbitOf gt r) (hy : y ∈ orbitOf gt r) (hne : x ≠ y) : ¬ EditLe (d - 1) x y := by
  intro hel
  rcases (orbitOf_mem_iff gt r x).mp hx with ⟨g1, hg1, rfl⟩
  rcases (orbitOf_mem_iff gt r y).mp hy with ⟨g2, hg2, rfl⟩
  have hinv_ok := groupOps_inv_ok gt g1 hg1
  have hinv_mem := groupOps_closed_inv gt g1 hg1
  have hcomp_mem := groupOps_closed_comp gt (invOp g1) hinv_mem g2 hg2
  have hel' : EditLe (d - 1) (applyOp (invOp g1) (applyOp g1 r)) (applyOp (invOp g1) (applyOp g2 r)) :=
    editLe_applyOp (invOp g1) hel
  rw [applyOp_inv_of_ok hinv_ok r, applyOp_comp (invOp g1) g2 r] at hel'
  have hmem : applyOp (compOp (invOp g1) g2) r ∈ orbitOf gt r :=
    (orbitOf_mem_iff gt r _).mpr ⟨compOp (invOp g1) g2, hcomp_mem, rfl⟩
  have hne' : r ≠ applyOp (compOp (invOp g1) g2) r := by
    intro heq
    have h1 : applyOp g1 r = applyOp g1 (applyOp (compOp (invOp g1) g2) r) := congrArg (applyOp g1) heq
    rw [← applyOp_comp (invOp g1) g2 r] at h1
    have hinv_inv_ok := groupOps_inv_ok gt (invOp g1) hinv_mem
    -- simpler: apply g1 to both sides directly via invOp
    have h2 : applyOp (invOp g1) (applyOp g1 r) = applyOp (invOp g1) (applyOp g2 r) := by
      rw [applyOp_inv_of_ok hinv_ok r, applyOp_comp (invOp g1) g2 r]; exact heq
    -- wait: we know applyOp (invOp g1) (applyOp g1 r) = r and applyOp (invOp g1) (applyOp g2 r) = applyOp (compOp (invOp g1) g2) r
    -- Since g1 is a bijection on finite Sym, applyOp g1 (applyOp (invOp g1) w) = w!
    -- Even easier: applyOp (invOp (invOp g1)) to h2? No, prove applyOp g1 is injective directly from applyOp_inv_of_ok!
    exact hne (by
      have h3 : applyOp (invOp g1) (applyOp g1 r) = applyOp (invOp g1) (applyOp g2 r) := h2
      -- Wait: applyOp (invOp g1) is left-inverse of applyOp g1; we need applyOp g1 (applyOp (invOp g1) u) = u!
      -- Use invOp (invOp g1) = g1 or directly show `applyOp g1 (applyOp (invOp g1) u) = u`?
      -- Wait: `applyOp_inv_of_ok hinv_inv_ok` says `applyOp (invOp (invOp g1)) (applyOp (invOp g1) u) = u`!
      -- Apply `applyOp (invOp (invOp g1))` to `h2`:
      have h4 := congrArg (applyOp (invOp (invOp g1))) h3
      rw [applyOp_inv_of_ok hinv_inv_ok (applyOp g1 r), applyOp_inv_of_ok hinv_inv_ok (applyOp g2 r)] at h4
      exact h4)
  exact farFromOther_sound hd r hs _ hmem hne' hel'

private theorem orbitCross_sound {gt : GroupTag} {d : Nat} (hd : 1 ≤ d) {r1 r2 : List Sym}
    (hc : orbitCrossFar gt d r1 r2 = true) {x y : List Sym}
    (hx : x ∈ orbitOf gt r1) (hy : y ∈ orbitOf gt r2) : ¬ EditLe (d - 1) x y := by
  intro hel
  rcases (orbitOf_mem_iff gt r1 x).mp hx with ⟨g1, hg1, rfl⟩
  rcases (orbitOf_mem_iff gt r2 y).mp hy with ⟨g2, hg2, rfl⟩
  have hinv_ok := groupOps_inv_ok gt g1 hg1
  have hinv_mem := groupOps_closed_inv gt g1 hg1
  have hcomp_mem := groupOps_closed_comp gt (invOp g1) hinv_mem g2 hg2
  have hel' : EditLe (d - 1) (applyOp (invOp g1) (applyOp g1 r1)) (applyOp (invOp g1) (applyOp g2 r2)) :=
    editLe_applyOp (invOp g1) hel
  rw [applyOp_inv_of_ok hinv_ok r1, applyOp_comp (invOp g1) g2 r2] at hel'
  have hmem : applyOp (compOp (invOp g1) g2) r2 ∈ orbitOf gt r2 :=
    (orbitOf_mem_iff gt r2 _).mpr ⟨compOp (invOp g1) g2, hcomp_mem, rfl⟩
  exact farFromMem_sound hd r1 hc _ hmem hel'

private theorem mem_append_or {x : List Sym} : ∀ {a b : List (List Sym)}, x ∈ a ++ b → x ∈ a ∨ x ∈ b
  | [], _, hm => Or.inr hm
  | _ :: _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: _, _, List.Mem.tail _ hm =>
    match mem_append_or hm with
    | Or.inl h => Or.inl (List.Mem.tail _ h)
    | Or.inr h => Or.inr h

private theorem orbitFarFromAll_sound {gt : GroupTag} {d : Nat} (hd : 1 ≤ d) {r : List Sym} :
    ∀ {rs : List (List Sym)}, orbitFarFromAll gt d r rs = true →
      ∀ {x y : List Sym}, x ∈ orbitOf gt r → y ∈ expandOrbits gt rs → ¬ EditLe (d - 1) x y
  | [], _, _, _, _, hy => nomatch hy
  | r2 :: rs, h, x, y, hx, hy => by
    change (match orbitCrossFar gt d r r2 with | true => orbitFarFromAll gt d r rs | false => false) = true at h
    cases hc : orbitCrossFar gt d r r2 with
    | false => rw [hc] at h; exact Bool.noConfusion h
    | true =>
      rw [hc] at h
      cases mem_append_or hy with
      | inl hy2 => exact orbitCross_sound hd hc hx hy2
      | inr hyrs => exact orbitFarFromAll_sound hd h hx hyrs

private theorem append_length_w : ∀ (a b : List (List Sym)), (a ++ b).length = a.length + b.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: xs, b => by
    change (xs ++ b).length + 1 = (xs.length + 1) + b.length
    rw [append_length_w xs b, Nat.succ_add]

private theorem getElem_append_left :
    ∀ (a b : List (List Sym)) (i : Nat) (hi : i < a.length) (hab : i < (a ++ b).length),
      (a ++ b)[i]'hab = a[i]'hi
  | [], _, _, hi, _ => False.elim (no_succ_le_zero hi)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, b, i + 1, hi, hab =>
    getElem_append_left xs b i (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hab)

private theorem getElem_append_right :
    ∀ (a b : List (List Sym)) (i : Nat) (_hge : a.length ≤ i) (hab : i < (a ++ b).length)
      (hb : i - a.length < b.length),
      (a ++ b)[i]'hab = b[i - a.length]'hb
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, 0, hge, _, _ => False.elim (no_succ_le_zero hge)
  | _ :: xs, b, i + 1, hge, hab, hb => by
    change (xs ++ b)[i]'(Nat.le_of_succ_le_succ hab) = b[(i + 1) - (xs.length + 1)]'hb
    have hsub : (i + 1) - (xs.length + 1) = i - xs.length := Nat.succ_sub_succ i xs.length
    have hb' : i - xs.length < b.length := by rw [← hsub]; exact hb
    have hrec := getElem_append_right xs b i (Nat.le_of_succ_le_succ hge) (Nat.le_of_succ_le_succ hab) hb'
    rw [hrec]
    have hcongr : ∀ (k : Nat) (hk : k < b.length), k = i - xs.length → b[i - xs.length]'hb' = b[k]'hk := by
      intro k hk heq
      subst heq
      rfl
    exact hcongr _ hb hsub

private theorem nat_sub_lt {i k m : Nat} (hge : k ≤ i) (hlt : i < k + m) : i - k < m := by
  induction k generalizing i with
  | zero => rw [Nat.zero_add] at hlt; rw [Nat.sub_zero]; exact hlt
  | succ k' ih =>
    cases i with
    | zero => exact False.elim (no_succ_le_zero hge)
    | succ i' =>
      rw [Nat.succ_sub_succ]
      rw [Nat.succ_add] at hlt
      exact ih (Nat.le_of_succ_le_succ hge) (Nat.le_of_succ_le_succ hlt)

private theorem nat_sub_ne {i j k : Nat} (hi : k ≤ i) (hj : k ≤ j) (hne : i ≠ j) : i - k ≠ j - k := by
  intro heq
  induction k generalizing i j with
  | zero => rw [Nat.sub_zero, Nat.sub_zero] at heq; exact hne heq
  | succ k' ih =>
    cases i with
    | zero => exact False.elim (no_succ_le_zero hi)
    | succ i' =>
      cases j with
      | zero => exact False.elim (no_succ_le_zero hj)
      | succ j' =>
        rw [Nat.succ_sub_succ, Nat.succ_sub_succ] at heq
        exact ih (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (fun h => hne (congrArg Nat.succ h)) heq

private theorem nat_lt_or_ge : ∀ (i k : Nat), i < k ∨ k ≤ i
  | _, 0 => Or.inr (Nat.zero_le _)
  | 0, _ + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le _))
  | i + 1, k + 1 =>
    match nat_lt_or_ge i k with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem allOrbitsFar_pairwise {gt : GroupTag} {d : Nat} (hd : 1 ≤ d) :
    ∀ {R : List (List Sym)}, allOrbitsFar gt d R = true →
      ∀ (i j : Nat) (hi : i < (expandOrbits gt R).length) (hj : j < (expandOrbits gt R).length),
        i ≠ j → ¬ EditLe (d - 1) (expandOrbits gt R)[i] (expandOrbits gt R)[j]
  | [], _, _, _, hi, _, _ => False.elim (no_succ_le_zero hi)
  | r :: rs, h, i, j, hi, hj, hne => by
    change (match orbitSelfFar gt d r with
            | false => false
            | true => match orbitFarFromAll gt d r rs with | true => allOrbitsFar gt d rs | false => false) = true at h
    cases hs : orbitSelfFar gt d r with
    | false => rw [hs] at h; exact Bool.noConfusion h
    | true =>
      rw [hs] at h
      cases hf : orbitFarFromAll gt d r rs with
      | false => rw [hf] at h; exact Bool.noConfusion h
      | true =>
        rw [hf] at h
        let O := orbitOf gt r
        let T := expandOrbits gt rs
        have hi' : i < (O ++ T).length := hi
        have hj' : j < (O ++ T).length := hj
        have hlen : (O ++ T).length = O.length + T.length := append_length_w O T
        change ¬ EditLe (d - 1) ((O ++ T)[i]'hi') ((O ++ T)[j]'hj')
        match nat_lt_or_ge i O.length, nat_lt_or_ge j O.length with
        | Or.inl hiO, Or.inl hjO =>
          rw [getElem_append_left O T i hiO hi', getElem_append_left O T j hjO hj']
          exact orbitSelf_sound hd hs (getElem_mem i hiO) (getElem_mem j hjO)
            (noDup_ne (noDup_orbitOf gt r) i j hiO hjO hne)
        | Or.inl hiO, Or.inr hjT =>
          have hjTlt : j - O.length < T.length := nat_sub_lt hjT (hlen ▸ hj')
          rw [getElem_append_left O T i hiO hi', getElem_append_right O T j hjT hj' hjTlt]
          exact orbitFarFromAll_sound hd hf (getElem_mem i hiO) (getElem_mem (j - O.length) hjTlt)
        | Or.inr hiT, Or.inl hjO =>
          have hiTlt : i - O.length < T.length := nat_sub_lt hiT (hlen ▸ hi')
          rw [getElem_append_right O T i hiT hi' hiTlt, getElem_append_left O T j hjO hj']
          intro hel
          exact orbitFarFromAll_sound hd hf (getElem_mem j hjO) (getElem_mem (i - O.length) hiTlt) (editLe_symm hel)
        | Or.inr hiT, Or.inr hjT =>
          have hiTlt : i - O.length < T.length := nat_sub_lt hiT (hlen ▸ hi')
          have hjTlt : j - O.length < T.length := nat_sub_lt hjT (hlen ▸ hj')
          rw [getElem_append_right O T i hiT hi' hiTlt, getElem_append_right O T j hjT hj' hjTlt]
          exact allOrbitsFar_pairwise hd h (i - O.length) (j - O.length) hiTlt hjTlt (nat_sub_ne hiT hjT hne)

theorem validFixed_of_orbits (gt : GroupTag) (q n d m : Nat) (hd : 1 ≤ d)
    (C R : List (List Sym))
    (heq : listWordEq C (expandOrbits gt R) = true)
    (hlen : C.length = m)
    (hok : allFixedOk q n C = true)
    (hfar : allOrbitsFar gt d R = true) :
    ValidFixedEditCode q n d m C := by
  have hC : C = expandOrbits gt R := listWordEq_sound heq
  refine ⟨hlen, allFixedOk_sound hok, ?_⟩
  subst hC
  exact allOrbitsFar_pairwise hd hfar

end Pilot2CCore
