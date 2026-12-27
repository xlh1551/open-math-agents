import CanangaInvert

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def cdyTerms (i : ℕ) : Finset (ℕ × ℕ) :=
  i.divisorsAntidiagonal.filter fun x => ArithmeticFunction.moebius x.1 ≠ 0

theorem cdy_radical (i : ℕ) : Squarefree (∏ p ∈ i.primeFactors, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq ne => ?_)
    fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree
  exact Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr ne)

theorem cdy_unique {i : ℕ} {x y : ℕ × ℕ} (hx : x ∈ cdyTerms i)
    (hy : y ∈ cdyTerms i) (eq : x.2 = y.2) : x = y := by
  have mx := (mem_filter.mp hx).1
  have my := (mem_filter.mp hy).1
  refine Prod.ext ?_ eq
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero
    (Nat.right_ne_zero_of_mem_divisorsAntidiagonal mx))
  rw [(Nat.mem_divisorsAntidiagonal.mp mx).1, eq, (Nat.mem_divisorsAntidiagonal.mp my).1]

-- The radical gives the largest possible first coordinate. Every other
-- surviving second coordinate is a nontrivial odd multiple of h.
theorem cdy_lead {i : ℕ} (odd : Odd i) :
    ∃ a h : ℕ, (a,h) ∈ cdyTerms i ∧ h ∣ i ∧ Odd h ∧
      ∀ x ∈ (cdyTerms i).erase (a,h), 3*h ≤ x.2 := by
  let a := ∏ p ∈ i.primeFactors, p
  obtain ⟨h, fact⟩ := (show a ∣ i from Nat.prod_primeFactors_dvd i)
  have dh : h ∣ i := by rw [fact]; exact dvd_mul_left _ _
  have mem : (a,h) ∈ cdyTerms i :=
    mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨fact.symm, odd.pos.ne'⟩,
      ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr (cdy_radical i)⟩
  refine ⟨a, h, mem, dh, odd.of_dvd_nat dh, ?_⟩
  intro x hx
  obtain ⟨ne, mx⟩ := mem_erase.mp hx
  obtain ⟨pair, nz⟩ := mem_filter.mp mx
  have sx := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp nz
  have dx := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal pair)).1
  have da : x.1 ∣ a := by
    rw [←Nat.prod_primeFactors_of_squarefree sx]
    exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono dx odd.pos.ne')
  obtain ⟨m, am⟩ := da
  have eq : x.2 = m*h := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero sx.ne_zero)
    rw [(Nat.mem_divisorsAntidiagonal.mp pair).1, ←mul_assoc, ←am, ←fact]
  have dm : m ∣ i := by
    rw [fact, am]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have nm : m ≠ 1 := by
    intro one
    apply ne
    apply cdy_unique mx mem
    simpa only [one, one_mul] using eq
  have om := Nat.odd_iff.mp (odd.of_dvd_nat dm)
  rw [eq]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms cdy_radical
#print axioms cdy_unique
#print axioms cdy_lead

end FiveSeedForest
