import LimoniumTail
import LimoniumLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def lmnExceptions (R : ℕ) := lmnTail R 0 R ∪ lmnTiny R

def lmnOdd (R : ℕ) := (range (2^(R-1))).image fun i => 2*i+1

noncomputable def lmnGood (R : ℕ) := lmnOdd R \ lmnExceptions R

theorem lmn_exceptions_card (R : ℕ) : 4000*(lmnExceptions R).card≤59*2^R := by
  have tail := lmn_tail_card R 0 R
  simp only [pow_zero,mul_one] at tail
  have tiny := lmn_tiny_sharp R
  have step := card_union_le (lmnTail R 0 R) (lmnTiny R)
  unfold lmnExceptions
  omega

theorem lmn_odd_size (R : ℕ) : (lmnOdd R).card=2^(R-1) := by
  rw [lmnOdd,card_image_of_injective,card_range]
  intro x y h
  dsimp at h
  omega

theorem lmn_odd_iff (pos : 1≤R) : r∈lmnOdd R ↔ r<2^R ∧ Odd r := by
  have span : 2^R=2^(R-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel pos]
  rw [lmnOdd,mem_image,span,Nat.odd_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have := mem_range.mp hi
    omega
  rintro ⟨small,odd⟩
  exact ⟨r/2,mem_range.mpr (by omega),by omega⟩

theorem lmn_good_iff (pos : 1≤R) :
    r∈lmnGood R ↔ r<2^R ∧ Odd r ∧ r∉lmnExceptions R := by
  rw [lmnGood,mem_sdiff,lmn_odd_iff pos,and_assoc]

theorem lmn_density (pos : 1≤R) :
    9705*2^(R-1)≤10000*(lmnGood R).card := by
  have cover : lmnOdd R ⊆ lmnGood R ∪ lmnExceptions R := by
    intro r hr
    by_cases h : r∈lmnExceptions R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hr,h⟩)
  have step := (card_le_card cover).trans (card_union_le _ _)
  rw [lmn_odd_size] at step
  have small := lmn_exceptions_card R
  rw [show 2^R=2^(R-1)*2 by rw [←pow_succ,Nat.sub_add_cancel pos]] at small
  omega

#print axioms lmn_exceptions_card
#print axioms lmn_odd_size
#print axioms lmn_odd_iff
#print axioms lmn_good_iff
#print axioms lmn_density

end FiveSeedForest
