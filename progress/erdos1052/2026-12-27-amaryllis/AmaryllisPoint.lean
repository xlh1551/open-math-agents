import AmaryllisFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M B A n p : ℕ}

-- On division by p every different prime in the support is retained.
theorem amy_erase (hp : p∈amyPrimes M n) :
    (amyPrimes M n).erase p ⊆ amyPrimes M (n/p) := by
  have pp := amy_prime hp
  obtain ⟨_,dv,np⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  have split : p*(n/p)=n := Nat.mul_div_cancel' dv
  have nz : n/p≠0 := by
    intro bad
    rw [bad,mul_zero] at split
    exact np split.symm
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  obtain ⟨fac,nd⟩ := mem_filter.mp mem
  have qp := Nat.prime_of_mem_primeFactors fac
  have hit : q∣p*(n/p) := by rw [split];exact Nat.dvd_of_mem_primeFactors fac
  have qd : q∣n/p := (qp.dvd_mul.mp hit).resolve_left
    (fun h => ne ((Nat.prime_dvd_prime_iff_eq qp pp).mp h))
  exact mem_filter.mpr ⟨qp.mem_primeFactors qd nz,nd⟩

theorem amy_quotient (hp : p∈amyPrimes M n) :
    ((1:ℚ)/p)*amyF M n ≤ (2/(p:ℚ))*amyF M (n/p) := by
  let S := (amyPrimes M n).erase p
  have sub : S⊆amyPrimes M (n/p) := amy_erase hp
  have part : (∏ q∈S,amyRatio q)≤amyF M (n/p) := by
    apply prod_le_prod_of_subset_of_one_le sub
    · exact fun q hq => zero_le_one.trans (amy_ratio_one (amy_prime (sub hq)))
    exact fun q hq _ => amy_ratio_one (amy_prime hq)
  have full : amyF M n=amyRatio p*(∏ q∈S,amyRatio q) :=
    (mul_prod_erase _ _ hp).symm
  have lo : (2:ℚ)≤p := by exact_mod_cast (amy_prime hp).two_le
  have den : (0:ℚ)<(p:ℚ)-1 := by linarith
  have pos : (0:ℚ)<p := by linarith
  have first : (1/(p:ℚ))*amyRatio p=1/((p:ℚ)-1) := by
    unfold amyRatio
    field_simp
  have bound : 1/((p:ℚ)-1)≤2/(p:ℚ) := (div_le_div_iff₀ den pos).mpr (by linarith)
  rw [full,←mul_assoc,first]
  exact (mul_le_mul_of_nonneg_left part (by positivity : 0≤1/((p:ℚ)-1))).trans
    (mul_le_mul_of_nonneg_right bound (zero_le_one.trans (amy_one M (n/p))))

theorem amy_excess (M n : ℕ) :
    amyF M n-1 ≤ ∑ p∈amyPrimes M n,((1:ℚ)/p)*amyF M n := by
  have loss := aly_product_loss (A:=amyPrimes M n) (u:=fun p => (1:ℚ)/p)
    (fun _ _ => by positivity) (fun p hp => by
      have le : (1:ℚ)≤p := by exact_mod_cast (amy_prime hp).pos
      exact (div_le_iff₀ (by linarith : (0:ℚ)<p)).mpr (by simpa using le))
  have up := mul_le_mul_of_nonneg_right loss (zero_le_one.trans (amy_one M n))
  rw [one_mul,add_mul,amy_recip,Finset.sum_mul] at up
  linarith only [up]

theorem amy_point (cover : ∀ p : ℕ,p.Prime → p≤B → p∣M) (na : n≤A) :
    amyF M n-1 ≤ ∑ p∈Ioc B A, if p∣n then (2/(p:ℚ))*amyF M (n/p) else 0 := by
  have sub : amyPrimes M n⊆Ioc B A := by
    intro p hp
    obtain ⟨fac,nd⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun le => nd (cover p (amy_prime hp) le)),
      (Nat.le_of_mem_primeFactors fac).trans na⟩
  apply (amy_excess M n).trans
  calc
    _ ≤ ∑ p∈amyPrimes M n, if p∣n then (2/(p:ℚ))*amyF M (n/p) else 0 := by
      apply sum_le_sum
      intro p hp
      rw [if_pos (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)]
      exact amy_quotient hp
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p _ _
      split
      · exact mul_nonneg (by positivity) (zero_le_one.trans (amy_one _ _))
      exact le_rfl

#print axioms amy_erase
#print axioms amy_quotient
#print axioms amy_excess
#print axioms amy_point

end FiveSeedForest
