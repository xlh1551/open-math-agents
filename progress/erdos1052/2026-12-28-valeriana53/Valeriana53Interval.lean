import Valeriana53Charges

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {b : Bool} {r v R T m P Q B : ℚ} {j t : ℕ}

def valLo (b : Bool) : ℕ := if b then 999848 else 999919

def valNear (b : Bool) (w : ℚ) : Prop :=
  ∃ k : ℕ, (valLo b : ℚ)/1000000 * 2^k ≤ w ∧ w ≤ 1000011/1000000 * 2^k

def valReady (b : Bool) (x : ValState) : Prop :=
  x.1.Nonempty ∧ x.1 ⊆ valBudget b ∧ x.2 ⊆ tulKeys b ∧
    valNear b (valBase x.1 * ∏ q ∈ x.2, vacCoeff q)

theorem val_endpoint (b : Bool) :
    (valLo b : ℚ)/1000000 * valRate (valBudget b) * (fmtRatio tmxH50.1 * (1+1/2^30)) ≤
      lotTail * urtP (tulKeys b) := by
  cases b <;> decide +kernel

theorem val_nonneg {X : Finset ℕ} (sub : X ⊆ tulKeys b) : 0 ≤ urtP X := by
  have big : ∀ q ∈ tulKeys b, 1 < q := by cases b <;> decide
  exact prod_nonneg fun q qm => (llb_y_pos (big q (sub qm))).le

theorem val_lower (rp : 0 < R) (tp : 0 < T) (vp : 0 < v) (pn : 0 ≤ P)
    (full : v * r ≤ B) (bn : 0 ≤ B)
    (cap : R * T ≤ valRate (valBudget b))
    (coeff : (valLo b : ℚ)/1000000 * valRate (valBudget b) * B ≤ lotTail * (Q * P))
    (other : lotTail * Q ≤ T * v) : (valLo b : ℚ)/1000000 * R * r ≤ P := by
  apply le_of_mul_le_mul_right _ (mul_pos tp vp)
  calc
    _ = (valLo b : ℚ)/1000000 * (R * T) * (v * r) := by ring
    _ ≤ (valLo b : ℚ)/1000000 * (R * T) * B := mul_le_mul_of_nonneg_left full (by positivity)
    _ ≤ (valLo b : ℚ)/1000000 * valRate (valBudget b) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by positivity)) bn
    _ ≤ lotTail * (Q * P) := coeff
    _ = lotTail * Q * P := by ring
    _ ≤ T * v * P := mul_le_mul_of_nonneg_right other pn
    _ = _ := mul_comm _ _

theorem val_near (large : 31 ≤ t) (mp : 0 ≤ m) (rp : 0 < R)
    (floor : 2 < m * r) (balance : m * r * 2^j = 2^t+1)
    (first : lotTail * P ≤ R * r) (second : (valLo b : ℚ)/1000000 * R * r ≤ P) :
    valNear b (m * P / R) := by
  obtain ⟨_, low, high⟩ := urt_power large floor balance
  refine ⟨t-j, (le_div_iff₀ rp).mpr ?_, (div_le_iff₀ rp).mpr ?_⟩
  · calc
      _ = (valLo b : ℚ)/1000000 * R * 2^(t-j) := by ring
      _ ≤ (valLo b : ℚ)/1000000 * R * (m * r) := mul_le_mul_of_nonneg_left low (by positivity)
      _ = m * ((valLo b : ℚ)/1000000 * R * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left second mp
  apply le_of_mul_le_mul_left _ lot_tail_pos
  calc
    _ = m * (lotTail * P) := by ring
    _ ≤ m * (R * r) := mul_le_mul_of_nonneg_left first mp
    _ = m * r * R := by ring
    _ ≤ 1000011/1000000 * lotTail * 2^(t-j) * R := mul_le_mul_of_nonneg_right high rp.le
    _ = _ := by ring

theorem val_weight {S L K H : Finset ℕ} (shape : S = crlLabels 53) (cap : valCap b L H)
    (sub : K ⊆ H) :
    valBase (valZ L K) * (∏ q ∈ K ∩ L, vacCoeff q) =
      (3:ℚ) * aubOdd S K * urtP (K ∩ L) / valRate (valZ L K) := by
  unfold vacCoeff valBase urtP
  rw [prod_mul_distrib, ←Nat.cast_prod, vac_odd, shape, val_odd cap sub, Nat.cast_mul]
  ring

#print axioms val_endpoint
#print axioms val_nonneg
#print axioms val_lower
#print axioms val_near
#print axioms val_weight

end FiveSeedForest
