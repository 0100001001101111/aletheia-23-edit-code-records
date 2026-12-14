import Init

/-!
Locked specification for `Pilot2_EditCodes_E2_12_4_Size56` (`PILOT2-EDIT2-12-4-SIZE56`),
matched 1:1 to `SOURCE.tex`.
Standalone Lean 4.36.0 `Init` core ONLY (zero Mathlib, zero custom axioms).
-/

namespace AletheiaSpec

/-- One single-character Levenshtein edit (unit cost 1): substitution, deletion, or insertion. -/
inductive EditStep : List Bool → List Bool → Prop where
  | sub (pre suf : List Bool) (a b : Bool) : EditStep (pre ++ a :: suf) (pre ++ b :: suf)
  | del (pre suf : List Bool) (a : Bool)   : EditStep (pre ++ a :: suf) (pre ++ suf)
  | ins (pre suf : List Bool) (a : Bool)   : EditStep (pre ++ suf) (pre ++ a :: suf)

/-- `EditLe k u v` holds iff `u` can be transformed into `v` using at most `k` single-character edits. -/
inductive EditLe : Nat → List Bool → List Bool → Prop where
  | refl (k : Nat) (u : List Bool) : EditLe k u u
  | step {k : Nat} {u w v : List Bool} : EditStep u w → EditLe k w v → EditLe (k + 1) u v

/-- Exact Hamming distance on equal-length binary words. -/
def hamming : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (if a == b then 0 else 1) + hamming xs ys

/-- Short-circuiting Boolean check that equal-length `u, v` have `hamming u v ≤ k`. -/
def hammingLe : Nat → List Bool → List Bool → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | k, a :: xs, b :: ys =>
    if a == b then hammingLe k xs ys
    else match k with
      | 0 => false
      | k' + 1 => hammingLe k' xs ys

/-- All single-character deletions of a binary word. -/
def delsOf : List Bool → List (List Bool)
  | [] => []
  | x :: xs => xs :: (delsOf xs).map (x :: ·)

/-- Fast bit-alignment characterization for Levenshtein distance `≤ 3` on equal-length words. -/
def fastClose3 (u v : List Bool) : Bool :=
  hammingLe 3 u v ||
  (delsOf u).any (fun du => (delsOf v).any (fun dv => hammingLe 1 du dv))

/-- Bitwise complement of a binary word. -/
def bitComp (w : List Bool) : List Bool :=
  w.map (fun b => !b)

/-- Hamming weight (number of `true` bits). -/
def hammingWeight : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + hammingWeight bs

/-- Exact specification of a binary fixed-length edit-distance `≥ 4` code of length `n` and size `m`. -/
def ValidEdit4Code (n m : Nat) (C : List (List Bool)) : Prop :=
  C.length = m ∧
  (∀ w ∈ C, w.length = n) ∧
  (∀ (i j : Nat) (hi : i < C.length) (hj : j < C.length),
    i ≠ j → ¬ EditLe 3 C[i] C[j])

/-- Published Yeung 2026-10-30 calibration witness for `E_2(11, 4) ≥ 33` (sha256: `ae414fe2fffabe7f018c5483a7ab6fcced7e1ff0f1e79c1cf5d33cac591f0dc7`). -/
def yeungCode33 : List (List Bool) := [
  [false, false, false, false, false, false, false, true, true, true, true],
  [false, false, false, false, false, true, true, false, false, true, true],
  [false, false, false, false, false, true, true, true, true, false, false],
  [false, false, false, false, true, false, false, false, true, false, false],
  [false, false, false, true, true, false, false, false, false, true, true],
  [false, false, false, true, true, false, true, true, false, false, false],
  [false, false, false, true, true, true, true, true, true, true, true],
  [false, false, true, false, false, false, true, false, false, false, false],
  [false, false, true, true, false, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, false, true, false, true],
  [false, true, false, false, false, false, true, false, true, false, true],
  [false, true, false, true, false, true, true, true, false, true, false],
  [false, true, false, true, true, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, false, false, false, true],
  [false, true, true, false, true, true, false, true, true, true, true],
  [false, true, true, true, false, true, false, false, true, true, false],
  [false, true, true, true, true, true, true, true, true, false, false],
  [true, false, false, false, false, false, false, false, false, false, true],
  [true, false, false, true, false, true, false, false, true, true, true],
  [true, false, false, true, false, true, true, true, false, false, true],
  [true, false, false, true, true, true, false, true, false, true, false],
  [true, false, true, false, false, true, false, true, true, true, false],
  [true, false, true, false, true, false, false, false, false, true, false],
  [true, false, true, true, true, false, false, true, true, false, false],
  [true, false, true, true, true, true, true, false, false, false, false],
  [true, true, false, false, false, false, false, true, true, false, false],
  [true, true, false, false, false, true, true, true, true, true, true],
  [true, true, false, false, true, true, false, false, false, false, false],
  [true, true, true, false, false, true, false, false, false, true, true],
  [true, true, true, false, true, false, true, true, false, false, false],
  [true, true, true, true, false, false, false, false, false, false, false],
  [true, true, true, true, false, false, false, true, true, true, true],
  [true, true, true, true, true, true, true, false, true, true, true]
]

/-- New candidate lower-bound witness for `E_2(12, 4) ≥ 56` (sha256: `5adffd4702d78c75cc2df759568520ea5cdf7fcfd9a0e5e44b856304d6592658`). -/
def code56 : List (List Bool) := [
  [false, false, false, false, false, false, false, false, true, true, true, true],
  [false, false, false, false, false, false, false, true, true, false, false, false],
  [false, false, false, false, false, true, false, true, false, true, true, false],
  [false, false, false, false, false, true, true, false, false, false, false, false],
  [false, false, false, false, true, true, true, true, true, true, true, true],
  [false, false, false, true, false, true, true, true, false, true, false, true],
  [false, false, false, true, true, false, false, false, false, false, false, false],
  [false, false, false, true, true, false, false, true, true, true, true, false],
  [false, false, false, true, true, true, false, true, false, false, true, true],
  [false, false, false, true, true, true, true, true, true, false, false, false],
  [false, false, true, false, false, true, false, true, false, false, false, true],
  [false, false, true, false, false, true, true, true, true, false, true, false],
  [false, false, true, false, true, false, false, true, false, false, true, false],
  [false, false, true, true, false, true, false, false, false, true, true, true],
  [false, false, true, true, true, true, false, true, true, true, false, true],
  [false, true, false, false, false, true, false, false, false, false, true, true],
  [false, true, false, false, true, false, false, true, false, true, false, false],
  [false, true, false, true, false, false, false, true, false, true, true, true],
  [false, true, false, true, true, true, true, false, false, true, false, false],
  [false, true, true, false, false, false, false, false, true, false, false, true],
  [false, true, true, false, false, false, false, true, true, true, true, false],
  [false, true, true, false, false, true, true, false, false, true, true, false],
  [false, true, true, false, true, false, true, false, false, false, false, false],
  [false, true, true, false, true, true, true, true, true, false, false, true],
  [false, true, true, true, false, true, false, true, true, false, true, true],
  [false, true, true, true, true, false, false, false, false, true, true, false],
  [false, true, true, true, true, false, false, true, true, false, false, false],
  [false, true, true, true, true, true, true, true, true, true, true, false],
  [true, false, false, false, false, false, false, false, false, false, false, true],
  [true, false, false, false, false, true, true, false, false, true, true, true],
  [true, false, false, false, false, true, true, true, true, false, false, true],
  [true, false, false, false, true, false, true, false, false, true, false, false],
  [true, false, false, true, false, false, false, false, false, true, true, false],
  [true, false, false, true, false, true, false, true, true, true, true, true],
  [true, false, false, true, true, false, false, true, true, false, false, true],
  [true, false, false, true, true, true, true, false, false, false, false, true],
  [true, false, false, true, true, true, true, true, false, true, true, false],
  [true, false, true, false, false, false, false, true, true, false, true, true],
  [true, false, true, false, true, true, true, false, true, false, false, false],
  [true, false, true, true, false, true, true, false, true, false, true, true],
  [true, false, true, true, true, false, true, true, true, true, false, false],
  [true, true, false, false, false, false, true, false, false, false, true, false],
  [true, true, false, false, true, false, true, true, true, false, false, false],
  [true, true, false, true, false, true, true, false, true, true, false, true],
  [true, true, false, true, true, false, false, false, false, true, false, true],
  [true, true, false, true, true, false, true, false, true, true, true, false],
  [true, true, true, false, false, false, false, false, false, true, true, true],
  [true, true, true, false, false, false, true, false, true, true, false, false],
  [true, true, true, false, false, true, true, false, false, false, false, true],
  [true, true, true, false, false, true, true, true, true, true, true, true],
  [true, true, true, false, true, false, false, false, true, false, true, false],
  [true, true, true, true, false, false, false, false, false, false, false, false],
  [true, true, true, true, true, false, false, true, true, true, true, true],
  [true, true, true, true, true, false, true, false, true, false, false, true],
  [true, true, true, true, true, true, true, false, false, true, true, true],
  [true, true, true, true, true, true, true, true, false, false, false, false]
]

/-- 1. Impostor control: `0101` vs `1010` has Hamming distance 4 yet edit distance `≤ 2`. -/
def ImpostorControlProp : Prop :=
  hamming [false, true, false, true] [true, false, true, false] = 4 ∧
  EditLe 2 [false, true, false, true] [true, false, true, false]

/-- 2. Exact alignment characterization for all equal-length binary words. -/
def AlignmentEquivProp : Prop :=
  ∀ (u v : List Bool), u.length = v.length → (EditLe 3 u v ↔ fastClose3 u v = true)

/-- 3. Calibration check on published 33-word `E_2(11, 4)` witness (rediscovery control). -/
def CalibrationYeungN11Size33Prop : Prop :=
  ValidEdit4Code 11 33 yeungCode33

/-- 4. Main target theorem: `E_2(12, 4) ≥ 56` (56 distinct 12-bit words, all 1,540 pairs `d_L ≥ 4`). -/
def RecordE2_12_4_Size56Prop : Prop :=
  ValidEdit4Code 12 56 code56

/-- 5. Structural theorem: `code56` is even-weight and invariant under Klein four-group `V_4`. -/
def Code56V4SymmetryProp : Prop :=
  (∀ w ∈ code56, w.reverse ∈ code56 ∧ bitComp w ∈ code56 ∧ (bitComp w).reverse ∈ code56) ∧
  (∀ w ∈ code56, hammingWeight w % 2 = 0)

end AletheiaSpec
