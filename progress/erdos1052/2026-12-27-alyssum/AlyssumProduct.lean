import AlyssumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem aly_product_loss {A : Finset ℕ} {u : ℕ → ℚ}
    (nonneg : ∀ p ∈ A, 0 ≤ u p) (unit : ∀ p ∈ A, u p ≤ 1) :
    1 ≤ (∏ p ∈ A, (1-u p)) + ∑ p ∈ A, u p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have nonnegA : ∀ q ∈ A, 0 ≤ u q := fun q hq => nonneg q (mem_insert_of_mem hq)
    have unitA : ∀ q ∈ A, u q ≤ 1 := fun q hq => unit q (mem_insert_of_mem hq)
    have prodLe : (∏ q ∈ A, (1-u q)) ≤ 1 := by
      calc
        _ ≤ ∏ _q ∈ A, (1 : ℚ) := Finset.prod_le_prod
          (fun q hq => sub_nonneg.mpr (unitA q hq))
          (fun q hq => sub_le_self _ (nonnegA q hq))
        _ = 1 := Finset.prod_const_one
    have mulLe : u p * (∏ q ∈ A, (1-u q)) ≤ u p := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left prodLe (nonneg p (mem_insert_self _ _))
    rw [Finset.prod_insert hp, Finset.sum_insert hp, sub_mul, one_mul]
    linarith only [ih nonnegA unitA, mulLe]

theorem aly_density_loss {b : ℕ} (sq : Squarefree b) (large : ∀ p ∈ b.primeFactors, 3 < p) :
    (1 : ℚ)/b ≤ alnMass b.primeFactors + ∑ p ∈ b.primeFactors, (3/(p : ℚ))*((1 : ℚ)/b) := by
  have big (p : ℕ) (hp : p ∈ b.primeFactors) : (3 : ℚ) < (p : ℚ) := by
    exact_mod_cast large p hp
  have pos (p : ℕ) (hp : p ∈ b.primeFactors) : 0 < (p : ℚ) := (by norm_num : (0 : ℚ) < 3).trans (big p hp)
  have loss := aly_product_loss (A := b.primeFactors) (u := fun p => 3/(p : ℚ))
    (fun p hp => div_nonneg (by norm_num) (pos p hp).le)
    (fun p hp => (div_le_iff₀ (pos p hp)).2 (by simpa only [one_mul] using (big p hp).le))
  have recip : (∏ p ∈ b.primeFactors, (1 : ℚ)/(p : ℚ)) = (1 : ℚ)/b := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Finset.prod_natCast,
      Nat.prod_primeFactors_of_squarefree sq]
  have mass : (∏ p ∈ b.primeFactors, (1-(3 : ℚ)/(p : ℚ))) * ((1 : ℚ)/b) = alnMass b.primeFactors := by
    rw [← recip, ← Finset.prod_mul_distrib, alnMass]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    unfold alnDensity
    field_simp [(pos p hp).ne']
  have scaled := mul_le_mul_of_nonneg_right loss (show 0 ≤ (1 : ℚ)/b by positivity)
  simpa only [one_mul, add_mul, mass, Finset.sum_mul] using scaled

#print axioms aly_product_loss
#print axioms aly_density_loss

end FiveSeedForest
