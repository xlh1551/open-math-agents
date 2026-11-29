import FourEightAllSegments
import FourEightManyRoots
namespace FourEightSupplier
open EvenFiveSource

section
variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (source : ∀ p∈simple n, 3∣p+1 → 5000≤p)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5)
    (four : n.factorization 5%8=4)
include h hs source big large four

/-- The complete list of possible odd prime divisors through four million. -/
theorem seed_below_four_million {q : ℕ} (qp : q.Prime) (q2 : q≠2)
    (seed : q∣1+5^n.factorization 5) (cut : q≤4000000) : q=313 ∨ q=3996793 :=
  shortlist_of_segments h hs four (all_segments (closed_simple h hs source big large four)) qp q2 seed cut

theorem second_large :
    ∃ q : ℕ, q.Prime ∧ q∈n.primeFactors ∧ q∣1+5^n.factorization 5 ∧
      3996793≤q ∧ (q≤4000000 → q=3996793 ∧ 55511∣n.factorization 5/4) := by
  obtain ⟨q,qp,q2,other,seed⟩ := second_exists h hs four large
  obtain ⟨_,mem⟩ := twenty_four h hs four qp q2 seed
  have orig := Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1
  have eq (cut : q≤4000000) := (seed_below_four_million h hs source big large four qp q2 seed cut).resolve_left other
  refine ⟨q,qp,orig,seed,?_,fun cut => ⟨eq cut,exponent_55511 four ((eq cut) ▸ seed)⟩⟩
  by_contra! small
  have := eq (by omega)
  omega

/-- Distinct divisors give distinct large primes via their multiplicative orders. -/
theorem many_large : (newOrders n).card≤(largeSeeds n).card :=
  count_of_segments h hs four (all_segments (closed_simple h hs source big large four))

theorem size_from_divisors : 4000001^(newOrders n).card ≤ n := by
  have subset : largeSeeds n ⊆ n.primeFactors := Finset.filter_subset _ _
  have prodDvd := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) subset).trans (Nat.prod_primeFactors_dvd n)
  calc
    4000001^(newOrders n).card ≤ 4000001^(largeSeeds n).card :=
      Nat.pow_le_pow_right (by decide) (many_large h hs source big large four)
    _ = ∏ _q ∈ largeSeeds n, 4000001 := by simp
    _ ≤ ∏ q ∈ largeSeeds n, q := Finset.prod_le_prod' fun q hq => (Finset.mem_filter.mp hq).2.1
    _ ≤ n := Nat.le_of_dvd h.2 prodDvd
end
end FourEightSupplier
