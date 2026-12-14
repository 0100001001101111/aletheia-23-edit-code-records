import Conjectures.Core

/-!
Zero-axiom (`[]`) orbit-level length & alphabet/length preservation lemmas:
proves `C.length = m` and `allFixedOk 3 n C = true` directly from the compact
representative list `R` (size ≤ 27) via `C = expandOrbits R`, eliminating deep
231-element `rfl` stacks in `Conjectures.lean`.
-/

namespace Pilot2BOrbitMeta

open AletheiaSpec Pilot2BCore

private theorem mem_append_or' {x : List Sym} :
    ∀ {a b : List (List Sym)}, x ∈ a ++ b → x ∈ a ∨ x ∈ b
  | [], _, hm => Or.inr hm
  | _ :: _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: _, _, List.Mem.tail _ hm =>
    match mem_append_or' hm with
    | Or.inl h => Or.inl (List.Mem.tail _ h)
    | Or.inr h => Or.inr h

private theorem append_length : ∀ (a b : List (List Sym)), (a ++ b).length = a.length + b.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: xs, b => by
    change (xs ++ b).length + 1 = (xs.length + 1) + b.length
    rw [append_length xs b, Nat.succ_add]

def orbitsTotalLen : List (List Sym) → Nat
  | [] => 0
  | r :: rs => (orbitOf r).length + orbitsTotalLen rs

theorem expandOrbits_length : ∀ (R : List (List Sym)), (expandOrbits R).length = orbitsTotalLen R
  | [] => rfl
  | r :: rs => by
    change (orbitOf r ++ expandOrbits rs).length = (orbitOf r).length + orbitsTotalLen rs
    rw [append_length, expandOrbits_length rs]

private theorem map_length_sym (f : Sym → Sym) : ∀ (w : List Sym), (w.map f).length = w.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (map_length_sym f xs)

private theorem revAux_length : ∀ (a c : List Sym), (List.reverseAux a c).length = a.length + c.length
  | [], _ => (Nat.zero_add _).symm
  | x :: xs, c => by
    change (List.reverseAux xs (x :: c)).length = (xs.length + 1) + c.length
    rw [revAux_length xs (x :: c)]
    change xs.length + (c.length + 1) = (xs.length + 1) + c.length
    rw [Nat.add_succ, Nat.succ_add]

private theorem reverse_length_sym (w : List Sym) : w.reverse.length = w.length := by
  change (List.reverseAux w []).length = w.length
  rw [revAux_length w []]
  exact Nat.add_zero w.length

theorem applyOp_length (g : SymOp) (w : List Sym) : (applyOp g w).length = w.length := by
  unfold applyOp
  cases g.rev with
  | false => exact map_length_sym (permFn g.perm) w
  | true => rw [reverse_length_sym, map_length_sym]

private theorem nat_beq_refl : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem symLtQ3 : ∀ (s : Sym), symLtQ 3 s = true
  | .s0 => rfl
  | .s1 => rfl
  | .s2 => rfl

private theorem wordSymsOk3 : ∀ (w : List Sym), wordSymsOk 3 w = true
  | [] => rfl
  | s :: ss => by
    change (match symLtQ 3 s with | true => wordSymsOk 3 ss | false => false) = true
    rw [symLtQ3 s, wordSymsOk3 ss]

private theorem allFixedOk3_of_len {n : Nat} :
    ∀ {L : List (List Sym)}, (∀ w ∈ L, w.length = n) → allFixedOk 3 n L = true
  | [], _ => rfl
  | w :: ws, h => by
    have hw : w.length = n := h w (List.Mem.head _)
    have hws : allFixedOk 3 n ws = true := allFixedOk3_of_len (fun x hx => h x (List.Mem.tail _ hx))
    change (match Nat.beq w.length n with
            | false => false
            | true => (match wordSymsOk 3 w with | false => false | true => allFixedOk 3 n ws)) = true
    rw [hw, nat_beq_refl n, wordSymsOk3 w, hws]

private theorem expandOrbits_len_eq {n : Nat} :
    ∀ {R : List (List Sym)}, (∀ r ∈ R, r.length = n) → ∀ w ∈ expandOrbits R, w.length = n
  | [], _, _, hm => nomatch hm
  | r :: rs, h, w, hm =>
    match mem_append_or' hm with
    | Or.inl hr => by
      rcases orbitOf_exists_op hr with ⟨g, rfl⟩
      rw [applyOp_length, h r (List.Mem.head _)]
    | Or.inr hrs =>
      expandOrbits_len_eq (fun x hx => h x (List.Mem.tail _ hx)) w hrs

theorem len_of_orbits {C R : List (List Sym)} {m : Nat}
    (heq : listWordEq C (expandOrbits R) = true) (hlen : orbitsTotalLen R = m) :
    C.length = m := by
  have hC : C = expandOrbits R := listWordEq_sound heq
  rw [hC, expandOrbits_length, hlen]

theorem allFixedOk3_of_orbits {n : Nat} {C R : List (List Sym)}
    (heq : listWordEq C (expandOrbits R) = true) (hok : allFixedOk 3 n R = true) :
    allFixedOk 3 n C = true := by
  have hC : C = expandOrbits R := listWordEq_sound heq
  rw [hC]
  exact allFixedOk3_of_len (expandOrbits_len_eq (fun r hr => (allFixedOk_sound hok r hr).1))

private theorem listWordEq_refl : ∀ (L : List (List Sym)), listWordEq L L = true
  | [] => rfl
  | x :: xs => by
    change (match wordEq x x with | true => listWordEq xs xs | false => false) = true
    rw [wordEq_refl x, listWordEq_refl xs]

private theorem append_assoc_w : ∀ (a b c : List (List Sym)), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => congrArg (x :: ·) (append_assoc_w xs b c)

theorem expandOrbits_append : ∀ (a b : List (List Sym)),
    expandOrbits (a ++ b) = expandOrbits a ++ expandOrbits b
  | [], _ => rfl
  | r :: rs, b => by
    change orbitOf r ++ expandOrbits (rs ++ b) = (orbitOf r ++ expandOrbits rs) ++ expandOrbits b
    rw [expandOrbits_append rs b, append_assoc_w]

theorem eq_expandOrbits_append {c1 c2 r1 r2 : List (List Sym)}
    (h1 : listWordEq c1 (expandOrbits r1) = true)
    (h2 : listWordEq c2 (expandOrbits r2) = true) :
    listWordEq (c1 ++ c2) (expandOrbits (r1 ++ r2)) = true := by
  rw [listWordEq_sound h1, listWordEq_sound h2, expandOrbits_append]
  exact listWordEq_refl _

theorem len_append {a b : List (List Sym)} {m1 m2 : Nat}
    (h1 : a.length = m1) (h2 : b.length = m2) : (a ++ b).length = m1 + m2 := by
  rw [append_length, h1, h2]

theorem allFixedOk_append {q n : Nat} :
    ∀ {a b : List (List Sym)}, allFixedOk q n a = true → allFixedOk q n b = true →
      allFixedOk q n (a ++ b) = true
  | [], _, _, hb => hb
  | w :: ws, b, ha, hb => by
    change (match Nat.beq w.length n with
            | false => false
            | true => (match wordSymsOk q w with | false => false | true => allFixedOk q n ws)) = true at ha
    cases h1 : Nat.beq w.length n with
    | false => rw [h1] at ha; exact Bool.noConfusion ha
    | true =>
      rw [h1] at ha
      cases h2 : wordSymsOk q w with
      | false => rw [h2] at ha; exact Bool.noConfusion ha
      | true =>
        rw [h2] at ha
        have hrec := allFixedOk_append ha hb
        change (match Nat.beq w.length n with
                | false => false
                | true => (match wordSymsOk q w with | false => false | true => allFixedOk q n (ws ++ b))) = true
        rw [h1, h2, hrec]

theorem allVarOk_append {q n : Nat} :
    ∀ {a b : List (List Sym)}, allVarOk q n a = true → allVarOk q n b = true →
      allVarOk q n (a ++ b) = true
  | [], _, _, hb => hb
  | w :: ws, b, ha, hb => by
    change (match Nat.ble w.length n with
            | false => false
            | true => (match wordSymsOk q w with | false => false | true => allVarOk q n ws)) = true at ha
    cases h1 : Nat.ble w.length n with
    | false => rw [h1] at ha; exact Bool.noConfusion ha
    | true =>
      rw [h1] at ha
      cases h2 : wordSymsOk q w with
      | false => rw [h2] at ha; exact Bool.noConfusion ha
      | true =>
        rw [h2] at ha
        have hrec := allVarOk_append ha hb
        change (match Nat.ble w.length n with
                | false => false
                | true => (match wordSymsOk q w with | false => false | true => allVarOk q n (ws ++ b))) = true
        rw [h1, h2, hrec]

private theorem allVarOk3_of_le {n : Nat} :
    ∀ {L : List (List Sym)}, (∀ w ∈ L, w.length ≤ n) → allVarOk 3 n L = true
  | [], _ => rfl
  | w :: ws, h => by
    have hw : w.length ≤ n := h w (List.Mem.head _)
    have hble : Nat.ble w.length n = true := by
      clear h ws
      induction hw with
      | refl =>
        induction w.length with
        | zero => rfl
        | succ _ ih => exact ih
      | step _ ih =>
        -- Prove Nat.ble a b = true → Nat.ble a (b + 1) = true
        have hstep : ∀ (a b : Nat), Nat.ble a b = true → Nat.ble a (b + 1) = true := by
          intro a
          induction a with
          | zero => intro _ _; rfl
          | succ a' iha =>
            intro b hb
            cases b with
            | zero => exact Bool.noConfusion hb
            | succ b' => exact iha b' hb
        exact hstep _ _ ih
    have hws : allVarOk 3 n ws = true := allVarOk3_of_le (fun x hx => h x (List.Mem.tail _ hx))
    change (match Nat.ble w.length n with
            | false => false
            | true => (match wordSymsOk 3 w with | false => false | true => allVarOk 3 n ws)) = true
    rw [hble, wordSymsOk3 w, hws]

private theorem expandOrbits_len_le {n : Nat} :
    ∀ {R : List (List Sym)}, (∀ r ∈ R, r.length ≤ n) → ∀ w ∈ expandOrbits R, w.length ≤ n
  | [], _, _, hm => nomatch hm
  | r :: rs, h, w, hm =>
    match mem_append_or' hm with
    | Or.inl hr => by
      rcases orbitOf_exists_op hr with ⟨g, rfl⟩
      rw [applyOp_length]
      exact h r (List.Mem.head _)
    | Or.inr hrs =>
      expandOrbits_len_le (fun x hx => h x (List.Mem.tail _ hx)) w hrs

theorem allVarOk3_of_orbits {n : Nat} {C R : List (List Sym)}
    (heq : listWordEq C (expandOrbits R) = true) (hok : allVarOk 3 n R = true) :
    allVarOk 3 n C = true := by
  have hC : C = expandOrbits R := listWordEq_sound heq
  rw [hC]
  exact allVarOk3_of_le (expandOrbits_len_le (fun r hr => (allVarOk_sound hok r hr).1))

-- Shallow pairwise append checker: avoids any deep List.drop on combined lists!
def farCross (d : Nat) : List (List Sym) → List (List Sym) → Bool
  | [], _ => true
  | w :: ws, B =>
    match farFromAll d w B with
    | true => farCross d ws B
    | false => false

private theorem farFromAll_append (d : Nat) (w : List Sym) :
    ∀ {a b : List (List Sym)}, farFromAll d w a = true → farFromAll d w b = true →
      farFromAll d w (a ++ b) = true
  | [], _, _, hb => hb
  | x :: xs, b, ha, hb => by
    change (match pairFar d w x with | true => farFromAll d w xs | false => false) = true at ha
    cases hp : pairFar d w x with
    | false => rw [hp] at ha; exact Bool.noConfusion ha
    | true =>
      rw [hp] at ha
      have hrec := farFromAll_append d w ha hb
      change (match pairFar d w x with | true => farFromAll d w (xs ++ b) | false => false) = true
      rw [hp, hrec]

theorem farCross_append_right (d : Nat) :
    ∀ {A B1 B2 : List (List Sym)}, farCross d A B1 = true → farCross d A B2 = true →
      farCross d A (B1 ++ B2) = true
  | [], _, _, _, _ => rfl
  | w :: ws, B1, B2, h1, h2 => by
    change (match farFromAll d w B1 with | true => farCross d ws B1 | false => false) = true at h1
    change (match farFromAll d w B2 with | true => farCross d ws B2 | false => false) = true at h2
    cases hw1 : farFromAll d w B1 with
    | false => rw [hw1] at h1; exact Bool.noConfusion h1
    | true =>
      rw [hw1] at h1
      cases hw2 : farFromAll d w B2 with
      | false => rw [hw2] at h2; exact Bool.noConfusion h2
      | true =>
        rw [hw2] at h2
        have hrec := farCross_append_right d h1 h2
        have hw12 := farFromAll_append d w hw1 hw2
        change (match farFromAll d w (B1 ++ B2) with | true => farCross d ws (B1 ++ B2) | false => false) = true
        rw [hw12, hrec]

theorem farCross_append_left (d : Nat) :
    ∀ {A1 A2 B : List (List Sym)}, farCross d A1 B = true → farCross d A2 B = true →
      farCross d (A1 ++ A2) B = true
  | [], _, _, _, h2 => h2
  | w :: ws, A2, B, h1, h2 => by
    change (match farFromAll d w B with | true => farCross d ws B | false => false) = true at h1
    cases hw : farFromAll d w B with
    | false => rw [hw] at h1; exact Bool.noConfusion h1
    | true =>
      rw [hw] at h1
      have hrec := farCross_append_left d h1 h2
      change (match farFromAll d w B with | true => farCross d (ws ++ A2) B | false => false) = true
      rw [hw, hrec]

theorem allFar_append (d : Nat) :
    ∀ {A B : List (List Sym)}, allFar d A = true → allFar d B = true → farCross d A B = true →
      allFar d (A ++ B) = true
  | [], _, _, hb, _ => hb
  | w :: ws, B, ha, hb, hc => by
    change (match farFromAll d w ws with | true => allFar d ws | false => false) = true at ha
    change (match farFromAll d w B with | true => farCross d ws B | false => false) = true at hc
    cases hwa : farFromAll d w ws with
    | false => rw [hwa] at ha; exact Bool.noConfusion ha
    | true =>
      rw [hwa] at ha
      cases hwc : farFromAll d w B with
      | false => rw [hwc] at hc; exact Bool.noConfusion hc
      | true =>
        rw [hwc] at hc
        have hrec := allFar_append d ha hb hc
        have hwab := farFromAll_append d w hwa hwc
        change (match farFromAll d w (ws ++ B) with | true => allFar d (ws ++ B) | false => false) = true
        rw [hwab, hrec]

end Pilot2BOrbitMeta
