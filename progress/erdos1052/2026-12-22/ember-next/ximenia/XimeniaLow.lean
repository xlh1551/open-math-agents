import WallwortBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α : Type} {S : Finset α} {f : α → ℤ} {ρ : α → ℕ}

theorem xm_small (card : S.card<2^r) (top : ∀ i ∈ S, |f i|≤2^n) :
    |∑ i ∈ S, f i|<(2:ℤ)^(r+n) := by
  have sz : (S.card:ℤ)<2^r := by exact_mod_cast card
  apply (Finset.abs_sum_le_sum_abs f S).trans_lt
  apply (Finset.sum_le_sum top).trans_lt
  rw [sum_const,nsmul_eq_mul,pow_add]
  exact mul_lt_mul_of_pos_right sz (by positivity)

theorem xm_low (card : S.card<2^r) (le : r+n≤k) (kl : k≤L)
    (dvd : (2:ℤ)^L ∣ ∑ i ∈ S, f i)
    (size : ∀ i ∈ S, |f i|≤2^(ρ i+n))
    (ord : ∀ i ∈ S, (2:ℤ)^(ρ i)∣f i)
    (gap : ∀ i ∈ S, ρ i+r+n≤k ∨ k≤ρ i) :
    (∑ i ∈ S, if ρ i<k then f i else 0)=0 := by
  let F := fun i => if ρ i<k then f i else (0:ℤ)
  have dv : (2:ℤ)^k ∣ ∑ i ∈ S, F i := by
    have hi : (2:ℤ)^k ∣ ∑ i ∈ S, (f i-F i) := by
      apply Finset.dvd_sum
      intro i hi
      by_cases lt : ρ i<k
      · simp [F,lt]
      simp only [F,if_neg lt,sub_zero]
      exact (pow_dvd_pow _ (by omega : k≤ρ i)).trans (ord i hi)
    rw [Finset.sum_sub_distrib] at hi
    have total := (pow_dvd_pow (2:ℤ) kl).trans dvd
    simpa using dvd_sub total hi
  have cap : ∀ i ∈ S, |F i|≤2^(k-r) := by
    intro i hi
    by_cases low : ρ i<k
    · rw [show F i=f i by simp [F,low]]
      exact (size i hi).trans (crocus_pow (by have := gap i hi;omega))
    simp only [F,if_neg low,abs_zero]
    positivity
  have hp := xm_small card cap
  rw [Nat.add_sub_of_le (by omega : r≤k)] at hp
  by_contra bad
  exact (not_lt_of_ge (crocus_le dv bad)) hp

#print axioms xm_small
#print axioms xm_low

end FiveSeedForest
