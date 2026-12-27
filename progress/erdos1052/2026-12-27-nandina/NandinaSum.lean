import NandinaLevel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

noncomputable def ndnPrefix (U : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => ndnPrefix U k ∪ ndnLevel U k

theorem ndn_prefix_mem (lt : i<k) (hit : e∈ndnLevel U i) : e∈ndnPrefix U k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [ndnPrefix]
    by_cases same : i=k
    · subst i
      exact mem_union_right _ hit
    exact mem_union_left _ (ih (by omega))

theorem ndn_sum (U k : ℕ) :
    33^(1+2*k)*(ndnPrefix U k).card ≤ 10000000*40^(1+2*k) := by
  induction k with
  | zero => simp [ndnPrefix]
  | succ k ih =>
    have step := (Nat.mul_le_mul_left (33^(1+2*k))
      (card_union_le (ndnPrefix U k) (ndnLevel U k)))
    rw [mul_add] at step
    have both := step.trans (Nat.add_le_add ih (ndn_level_card U k))
    rw [←add_mul] at both
    rw [ndnPrefix,show 1+2*(k+1)=1+2*k+2 by omega,pow_add,pow_add]
    calc
      _ = 33^2*(33^(1+2*k)*(ndnPrefix U k ∪ ndnLevel U k).card) := by ring
      _ ≤ 33^2*((10000000+6*776057)*40^(1+2*k)) := Nat.mul_le_mul_left _ both
      _ = (33^2*(10000000+6*776057))*40^(1+2*k) := by ring
      _ ≤ (40^2*10000000)*40^(1+2*k) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring

theorem ndn_shift (U k : ℕ) :
    33^(1+2*k+6)*(ndnPrefix U k).card ≤ 3200000*40^(1+2*k+6) := by
  rw [pow_add,pow_add]
  calc
    _ = 33^6*(33^(1+2*k)*(ndnPrefix U k).card) := by ring
    _ ≤ 33^6*(10000000*40^(1+2*k)) := Nat.mul_le_mul_left _ (ndn_sum U k)
    _ = (10000000*33^6)*40^(1+2*k) := by ring
    _ ≤ (3200000*40^6)*40^(1+2*k) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem ndn_prefix_card (le : 1+2*k+6≤U) :
    (ndnPrefix U k).card ≤ 3200000*2^((5*U+17)/18) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<33^(1+2*k+6))
  apply (ndn_shift U k).trans
  apply (Nat.mul_le_mul_left 3200000 (mhn_scale _)).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

noncomputable def ndnAbsolute (U : ℕ) : Finset ℕ :=
  ndnPrefix U ((U-7)/2) ∪ range (2^((U+4)/4))

theorem ndn_absolute_card (lo : 8≤U) :
    (ndnAbsolute U).card≤3200001*2^((5*U+17)/18) := by
  unfold ndnAbsolute
  apply (card_union_le _ _).trans
  rw [card_range]
  have b : (U+4)/4≤(5*U+17)/18 := by omega
  apply (Nat.add_le_add (ndn_prefix_card (by omega : 1+2*((U-7)/2)+6≤U))
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) b)).trans
  exact le_of_eq (by ring)

#print axioms ndn_prefix_mem
#print axioms ndn_sum
#print axioms ndn_shift
#print axioms ndn_prefix_card
#print axioms ndn_absolute_card

end FiveSeedForest
