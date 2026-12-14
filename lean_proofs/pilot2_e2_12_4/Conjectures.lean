import Spec
import Warmup
import Conjectures.Core
import Conjectures.Y33_0
import Conjectures.Y33_1
import Conjectures.C56_0
import Conjectures.C56_1
import Conjectures.C56_2
import Conjectures.C56_3
import Conjectures.C56_4
import Conjectures.C56_5

/-!
Root module assembling all certified Pilot 2 theorems:
  1. `calibration_yeung_n11_size33` (`E_2(11, 4) ≥ 33` published control — `REDISCOVERY_NOT_NOVEL`),
  2. `record_e2_12_4_size56` (`E_2(12, 4) ≥ 56` new lower-bound record candidate, all 1,540 pairs),
  3. `code56_v4_symmetry` (Klein four-group `V_4` invariance + even Hamming weight).

Zero Mathlib, zero `native_decide`, zero axioms (`[]`).
-/

open AletheiaSpec Pilot2Core

private theorem yeung33_all_far : allFarE yeungCode33 = true :=
  allFarE_of_batch 11 yeungCode33 yeung33_s0 yeung33_s1

theorem calibration_yeung_n11_size33 : AletheiaSpec.CalibrationYeungN11Size33Prop :=
  validEdit4Code_of_farE 11 33 yeungCode33 rfl rfl yeung33_all_far

private theorem code56_all_far : allFarE code56 = true :=
  allFarE_step_drop 0 5 code56 code56_s0
    (allFarE_step_drop 5 5 code56 code56_s1
      (allFarE_step_drop 10 6 code56 code56_s2
        (allFarE_step_drop 16 7 code56 code56_s3
          (allFarE_step_drop 23 9 code56 code56_s4 code56_s5))))

theorem record_e2_12_4_size56 : AletheiaSpec.RecordE2_12_4_Size56Prop :=
  validEdit4Code_of_farE 12 56 code56 rfl rfl code56_all_far

-- ===================== V_4 Symmetry & Even-Weight Structure of code56 =====================

private theorem bool_and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem eqB_sound : ∀ {u v : List Bool}, eqB u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | false :: _, [], h => Bool.noConfusion h
  | true :: _, [], h => Bool.noConfusion h
  | false :: _, false :: _, h => congrArg (false :: ·) (eqB_sound h)
  | true :: _, true :: _, h => congrArg (true :: ·) (eqB_sound h)
  | false :: _, true :: _, h => Bool.noConfusion h
  | true :: _, false :: _, h => Bool.noConfusion h

private def memBool (x : List Bool) : List (List Bool) → Bool
  | [] => false
  | y :: ys =>
    match eqB x y with
    | true => true
    | false => memBool x ys

private theorem memBool_sound (x : List Bool) :
    ∀ {l : List (List Bool)}, memBool x l = true → x ∈ l
  | [], h => Bool.noConfusion h
  | y :: ys, h => by
    change (match eqB x y with | true => true | false => memBool x ys) = true at h
    cases hxy : eqB x y with
    | true =>
      rw [eqB_sound hxy]
      exact List.Mem.head _
    | false =>
      rw [hxy] at h
      exact List.Mem.tail _ (memBool_sound x h)

private def v4WordOk (w : List Bool) : Bool :=
  match memBool w.reverse code56 with
  | false => false
  | true =>
    match memBool (bitComp w) code56 with
    | false => false
    | true => memBool (bitComp w).reverse code56

private def checkV4Batch : Nat → List (List Bool) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | m + 1, w :: ws =>
    match v4WordOk w with
    | false => false
    | true => checkV4Batch m ws

private def allV4Ok : List (List Bool) → Bool
  | [] => true
  | w :: ws =>
    match v4WordOk w with
    | false => false
    | true => allV4Ok ws

private theorem allV4Ok_of_batch :
    ∀ (m : Nat) (L : List (List Bool)),
      checkV4Batch m L = true → allV4Ok (L.drop m) = true → allV4Ok L = true
  | 0, _, _, hd => hd
  | _ + 1, [], _, _ => rfl
  | m + 1, w :: ws, hb, hd => by
    change (match v4WordOk w with | false => false | true => checkV4Batch m ws) = true at hb
    cases hw : v4WordOk w with
    | false =>
      rw [hw] at hb
      exact Bool.noConfusion hb
    | true =>
      rw [hw] at hb
      have hrec : allV4Ok ws = true := allV4Ok_of_batch m ws hb hd
      change (match v4WordOk w with | false => false | true => allV4Ok ws) = true
      rw [hw, hrec]

private theorem v4WordOk_sound {w : List Bool} (h : v4WordOk w = true) :
    w.reverse ∈ code56 ∧ bitComp w ∈ code56 ∧ (bitComp w).reverse ∈ code56 := by
  unfold v4WordOk at h
  cases h1 : memBool w.reverse code56 with
  | false =>
    rw [h1] at h
    exact Bool.noConfusion h
  | true =>
    rw [h1] at h
    cases h2 : memBool (bitComp w) code56 with
    | false =>
      rw [h2] at h
      exact Bool.noConfusion h
    | true =>
      rw [h2] at h
      exact ⟨memBool_sound _ h1, memBool_sound _ h2, memBool_sound _ h⟩

private theorem v4_all_sound :
    ∀ {L : List (List Bool)}, allV4Ok L = true →
      ∀ w ∈ L, w.reverse ∈ code56 ∧ bitComp w ∈ code56 ∧ (bitComp w).reverse ∈ code56
  | [], _, _, hm => nomatch hm
  | x :: xs, h, w, hm => by
    change (match v4WordOk x with | false => false | true => allV4Ok xs) = true at h
    cases hx : v4WordOk x with
    | false =>
      rw [hx] at h
      exact Bool.noConfusion h
    | true =>
      rw [hx] at h
      cases hm with
      | head _ => exact v4WordOk_sound hx
      | tail _ hm' => exact v4_all_sound h w hm'

private theorem evenWeight_all_sound :
    ∀ {L : List (List Bool)},
      L.all (fun w => hammingWeight w % 2 == 0) = true →
      ∀ w ∈ L, hammingWeight w % 2 = 0
  | [], _, _, hm => nomatch hm
  | _ :: _, h, w, hm => by
    have hx := bool_and_l h
    have hxs := bool_and_r h
    cases hm with
    | head _ => exact Nat.eq_of_beq_eq_true hx
    | tail _ hm' => exact evenWeight_all_sound hxs w hm'

private theorem code56_v4_b0 : checkV4Batch 14 (code56.drop 0) = true := rfl
private theorem code56_v4_b1 : checkV4Batch 14 (code56.drop 14) = true := rfl
private theorem code56_v4_b2 : checkV4Batch 14 (code56.drop 28) = true := rfl
private theorem code56_v4_b3 : allV4Ok (code56.drop 42) = true := rfl

private theorem list_drop_add_v4 {α : Type} :
    ∀ (a b : Nat) (l : List α), (l.drop a).drop b = l.drop (a + b)
  | 0, b, l => by
    change l.drop b = l.drop (0 + b)
    rw [Nat.zero_add]
  | a + 1, b, [] => by
    change [].drop b = [].drop (a + 1 + b)
    cases b <;> rfl
  | a + 1, b, _ :: xs => by
    rw [Nat.succ_add]
    exact list_drop_add_v4 a b xs

private theorem allV4Ok_step_drop (start m : Nat) (L : List (List Bool))
    (hb : checkV4Batch m (L.drop start) = true)
    (ht : allV4Ok (L.drop (start + m)) = true) :
    allV4Ok (L.drop start) = true := by
  rw [← list_drop_add_v4 start m L] at ht
  exact allV4Ok_of_batch m (L.drop start) hb ht

private theorem code56_v4_check : allV4Ok code56 = true :=
  allV4Ok_step_drop 0 14 code56 code56_v4_b0
    (allV4Ok_step_drop 14 14 code56 code56_v4_b1
      (allV4Ok_step_drop 28 14 code56 code56_v4_b2 code56_v4_b3))

private theorem code56_even_check :
    code56.all (fun w => hammingWeight w % 2 == 0) = true := rfl

theorem code56_v4_symmetry : AletheiaSpec.Code56V4SymmetryProp :=
  ⟨v4_all_sound code56_v4_check, evenWeight_all_sound code56_even_check⟩
