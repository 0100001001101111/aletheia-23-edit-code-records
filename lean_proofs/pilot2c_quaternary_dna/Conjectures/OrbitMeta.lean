import Conjectures.Core

/-!
Zero-axiom (`[]`) orbit-level length & alphabet preservation lemmas for Pilot 2C (`q = 4`):
proves `C.length = m` and `allFixedOk 4 n C = true` directly from the compact
representative list `R` via `C = expandOrbits gt R`, keeping every AST shallow.
-/

namespace Pilot2COrbitMeta

open AletheiaSpec Pilot2CCore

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

def orbitsTotalLen (gt : GroupTag) : List (List Sym) → Nat
  | [] => 0
  | r :: rs => (orbitOf gt r).length + orbitsTotalLen gt rs

theorem expandOrbits_length (gt : GroupTag) : ∀ (R : List (List Sym)), (expandOrbits gt R).length = orbitsTotalLen gt R
  | [] => rfl
  | r :: rs => by
    change (orbitOf gt r ++ expandOrbits gt rs).length = (orbitOf gt r).length + orbitsTotalLen gt rs
    rw [append_length, expandOrbits_length gt rs]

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
  | false => exact map_length_sym (applyPerm g) w
  | true => rw [reverse_length_sym, map_length_sym]

private theorem nat_beq_refl : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem symLtQ4 : ∀ (s : Sym), symLtQ 4 s = true
  | .s0 => rfl | .s1 => rfl | .s2 => rfl | .s3 => rfl

private theorem wordSymsOk4 : ∀ (w : List Sym), wordSymsOk 4 w = true
  | [] => rfl
  | s :: ss => by
    change (match symLtQ 4 s with | true => wordSymsOk 4 ss | false => false) = true
    rw [symLtQ4 s, wordSymsOk4 ss]

private theorem allFixedOk4_of_len {n : Nat} :
    ∀ {L : List (List Sym)}, (∀ w ∈ L, w.length = n) → allFixedOk 4 n L = true
  | [], _ => rfl
  | w :: ws, h => by
    have hw : w.length = n := h w (List.Mem.head _)
    have hws : allFixedOk 4 n ws = true := allFixedOk4_of_len (fun x hx => h x (List.Mem.tail _ hx))
    change (match Nat.beq w.length n with
            | false => false
            | true => (match wordSymsOk 4 w with | false => false | true => allFixedOk 4 n ws)) = true
    rw [hw, nat_beq_refl n, wordSymsOk4 w, hws]

private theorem expandOrbits_len_eq {gt : GroupTag} {n : Nat} :
    ∀ {R : List (List Sym)}, (∀ r ∈ R, r.length = n) → ∀ w ∈ expandOrbits gt R, w.length = n
  | [], _, _, hm => nomatch hm
  | r :: rs, h, w, hm =>
    match mem_append_or' hm with
    | Or.inl hr => by
      rcases (orbitOf_mem_iff gt r w).mp hr with ⟨g, _, rfl⟩
      rw [applyOp_length, h r (List.Mem.head _)]
    | Or.inr hrs =>
      expandOrbits_len_eq (fun x hx => h x (List.Mem.tail _ hx)) w hrs

theorem len_of_orbits {gt : GroupTag} {C R : List (List Sym)} {m : Nat}
    (heq : listWordEq C (expandOrbits gt R) = true) (hlen : orbitsTotalLen gt R = m) :
    C.length = m := by
  have hC : C = expandOrbits gt R := listWordEq_sound heq
  rw [hC, expandOrbits_length, hlen]

theorem allFixedOk4_of_orbits {gt : GroupTag} {n : Nat} {C R : List (List Sym)}
    (heq : listWordEq C (expandOrbits gt R) = true) (hok : allFixedOk 4 n R = true) :
    allFixedOk 4 n C = true := by
  have hC : C = expandOrbits gt R := listWordEq_sound heq
  rw [hC]
  exact allFixedOk4_of_len (expandOrbits_len_eq (fun r hr => (allFixedOk_sound hok r hr).1))

private theorem listWordEq_refl : ∀ (L : List (List Sym)), listWordEq L L = true
  | [] => rfl
  | x :: xs => by
    change (match wordEq x x with | true => listWordEq xs xs | false => false) = true
    rw [wordEq_refl x, listWordEq_refl xs]

private theorem append_assoc_w : ∀ (a b c : List (List Sym)), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => congrArg (x :: ·) (append_assoc_w xs b c)

theorem expandOrbits_append (gt : GroupTag) : ∀ (a b : List (List Sym)),
    expandOrbits gt (a ++ b) = expandOrbits gt a ++ expandOrbits gt b
  | [], _ => rfl
  | r :: rs, b => by
    change orbitOf gt r ++ expandOrbits gt (rs ++ b) = (orbitOf gt r ++ expandOrbits gt rs) ++ expandOrbits gt b
    rw [expandOrbits_append gt rs b, append_assoc_w]

theorem eq_expandOrbits_append {gt : GroupTag} {c1 c2 r1 r2 : List (List Sym)}
    (h1 : listWordEq c1 (expandOrbits gt r1) = true)
    (h2 : listWordEq c2 (expandOrbits gt r2) = true) :
    listWordEq (c1 ++ c2) (expandOrbits gt (r1 ++ r2)) = true := by
  rw [listWordEq_sound h1, listWordEq_sound h2, expandOrbits_append]
  exact listWordEq_refl _

theorem orbitsTotalLen_append (gt : GroupTag) : ∀ (a b : List (List Sym)),
    orbitsTotalLen gt (a ++ b) = orbitsTotalLen gt a + orbitsTotalLen gt b
  | [], _ => (Nat.zero_add _).symm
  | r :: rs, b => by
    change (orbitOf gt r).length + orbitsTotalLen gt (rs ++ b) =
           ((orbitOf gt r).length + orbitsTotalLen gt rs) + orbitsTotalLen gt b
    rw [orbitsTotalLen_append gt rs b, Nat.add_assoc]

theorem orbitsTotalLen_combine {gt : GroupTag} {a b : List (List Sym)} {m1 m2 : Nat}
    (h1 : orbitsTotalLen gt a = m1) (h2 : orbitsTotalLen gt b = m2) :
    orbitsTotalLen gt (a ++ b) = m1 + m2 := by
  rw [orbitsTotalLen_append, h1, h2]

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

end Pilot2COrbitMeta
