import MahoniaLevel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

theorem mhn_scale (R : ℕ) : 40^R≤33^R*2^((5*R+17)/18) := by
  let t := (5*R+17)/18
  apply (Nat.pow_le_pow_iff_left (by decide : (18:ℕ)≠0)).mp
  calc
    _ = (40^18)^R := by rw [←pow_mul,mul_comm,pow_mul]
    _ ≤ (33^18*2^5)^R := Nat.pow_le_pow_left (by decide) _
    _ = 33^(R*18)*2^(5*R) := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm 18]
    _ ≤ 33^(R*18)*2^(t*18) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by unfold t;omega))
    _ = _ := by rw [pow_mul,pow_mul,mul_pow]

theorem mhn_words (R : ℕ) : (mhnPrior_quillAll R).card≤776057*2^((5*R+17)/18) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<33^R)
  apply (mhnPrior_quill_all_count R).trans
  exact (Nat.mul_le_mul_left 776057 (mhn_scale R)).trans (le_of_eq (by ring))

noncomputable def mhnExceptions (R k : ℕ) :=
  (mhnPrefix R k ∪ range (2^(k+17))) ∩ range (2^R)

theorem mhn_subset (R k : ℕ) : mhnExceptions R k ⊆ range (2^R) :=
  inter_subset_right

theorem mhn_count (le : k+1≤R) :
    (mhnExceptions R k).card≤2^(23+(5*R+17)/18+k) := by
  let t := (5*R+17)/18
  have a := (mhn_prefix_card le).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (mhn_words R)))
  have b : 2^(k+17)≤2^17*2^t*2^k := by
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold mhnExceptions
  apply (card_le_card inter_subset_left).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  apply (Nat.add_le_add a b).trans
  calc
    _ = (6*776057+2^17)*(2^t*2^k) := by unfold t; ring
    _ ≤ 2^23*(2^t*2^k) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [←pow_add,←pow_add,←add_assoc]

#print axioms mhn_scale
#print axioms mhn_words
#print axioms mhn_subset
#print axioms mhn_count

end FiveSeedForest
