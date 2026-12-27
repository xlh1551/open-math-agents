import KigeliaExamples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def lmnWords : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => {0,1}
  | 2 => {0,2,3}
  | 3 => {0,4,6,7}
  | m+4 => ((lmnWords (m+3)).image fun z => 2*z) ∪ ((lmnWords m).image fun z => 16*z+15)

def lmnCount : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | m+4 => lmnCount (m+3)+lmnCount m

theorem lmn_words_card (n : ℕ) : (lmnWords n).card ≤ lmnCount n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<4
    · interval_cases n <;> decide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤n)
    rw [lmnWords,lmnCount]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (ih (m+3) (by omega))) (card_image_le.trans (ih m (by omega))))

theorem lmn_zero (m : ℕ) : 0∈lmnWords m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m<4
    · interval_cases m <;> decide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤m)
    rw [lmnWords]
    exact mem_union_left _ (mem_image.mpr ⟨0,ih (m+3) (by omega),by simp⟩)

theorem lmn_short (legal : Ivy z) (m : ℕ) (small : m<4) : z%2^m∈lmnWords m := by
  have rem : z%8=0 ∨ z%8=4 ∨ z%8=6 ∨ z%8=7 := by
    induction legal <;> omega
  interval_cases m <;> rw [lmnWords] <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] <;> omega

theorem lmn_suffix (legal : Ivy z) (m : ℕ) : z%2^m∈lmnWords m := by
  induction legal generalizing m with
  | zero => rw [Nat.zero_mod];exact lmn_zero m
  | @even x h ih =>
    by_cases small : m<4
    · exact lmn_short (.even h) m small
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤m)
    rw [lmnWords]
    refine mem_union_left _ (mem_image.mpr ⟨_,ih (m+3),?_⟩)
    rw [show m+4=1+(m+3) by omega,pow_add (2:ℕ) 1,pow_one,Nat.mod_mul,
      show 2*x%2=0 by omega,show 2*x/2=x by omega,zero_add]
  | @ones x h ih =>
    by_cases small : m<4
    · exact lmn_short (.ones h) m small
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤m)
    rw [lmnWords]
    refine mem_union_right _ (mem_image.mpr ⟨_,ih m,?_⟩)
    rw [show m+4=4+m by omega,pow_add,show (2:ℕ)^4=16 by decide,Nat.mod_mul,
      show (16*x+15)%16=15 by omega,show (16*x+15)/16=x by omega,add_comm]

theorem lmn_half (legal : Ivy z) (even : z%2=0) : Ivy (z/2) := by
  cases legal with
  | zero => exact Ivy.zero
  | @even x h => rw [show 2*x/2=x by omega];exact h
  | ones => omega

theorem lmn_word (legal : Ivy (d-1)) (eight : d%8=1) (lo : 3≤u) :
    ∃ x∈lmnWords (u-3), (d-1)%2^u=8*x := by
  have a := lmn_half legal (by omega)
  have b := lmn_half a (by omega)
  have c := lmn_half b (by omega)
  rw [show (d-1)/2/2/2=(d-1)/8 by omega] at c
  refine ⟨_,lmn_suffix c (u-3),?_⟩
  rw [show 2^u=8*2^(u-3) by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.add_sub_of_le lo],
    Nat.mod_mul,show (d-1)%8=0 by omega,zero_add]

#print axioms lmn_words_card
#print axioms lmn_zero
#print axioms lmn_short
#print axioms lmn_suffix
#print axioms lmn_half
#print axioms lmn_word

end FiveSeedForest
