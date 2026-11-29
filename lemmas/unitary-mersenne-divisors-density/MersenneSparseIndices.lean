import MersennePrimeSieve

namespace MersenneOddPeriods.Sieve

private theorem count_le (P : Finset Nat.Primes) (i : ℕ) : count P i ≤ (i+1).primeFactors.card := by
  unfold count hit
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card_of_injOn (fun p : Nat.Primes => (p:ℕ))
    (fun p (hp : p∈P.filter (fun p : Nat.Primes => (p:ℕ)∣i+1)) =>
      Nat.mem_primeFactors.mpr ⟨p.property,(Finset.mem_filter.mp hp).2,Nat.succ_ne_zero i⟩)
    (fun _ _ _ _ h => Subtype.ext h)

/-- Fixed bounds on the distinct prime factor count give a set of natural density zero.
The count uses positive integers 1 through N. -/
theorem few_factors_density_zero (K : ℕ) {ε : ℝ} (positive : 0<ε) :
    ∃ T>0, ∀ N≥T, (((Finset.range N).filter (fun i => (i+1).primeFactors.card≤K)).card : ℝ) ≤ ε*N := by
  classical
  obtain ⟨P,mu⟩ := large_mean (max (2*(K:ℝ)+1) (8/ε))
  let L := modulus P
  have lp : 0<L := Finset.prod_pos (fun p _ => p.property.pos)
  refine ⟨L,lp,?_⟩
  intro N big
  let M := (N/L+1)*L
  have split := Nat.mod_add_div N L
  have rem := Nat.mod_lt N lp
  have lo : N≤M := by dsimp [M]; rw [Nat.add_mul,Nat.mul_comm (N/L) L]; omega
  have hi : M≤2*N := by dsimp [M]; rw [Nat.add_mul,Nat.mul_comm (N/L) L]; omega
  have mult : modulus P∣M := dvd_mul_left .. 
  let A := (Finset.range N).filter (fun i => (i+1).primeFactors.card≤K)
  have sub : A⊆Finset.range M := (Finset.filter_subset ..).trans (Finset.range_mono lo)
  have posmu : 0<mean P := by have := (le_max_left (2*(K:ℝ)+1) (8/ε)).trans_lt mu; linarith [Nat.cast_nonneg (α:=ℝ) K]
  have high := (le_max_left (2*(K:ℝ)+1) (8/ε)).trans_lt mu
  have one (i : ℕ) (hm : i∈A) : (mean P)^2/4 ≤ (count P i-mean P)^2 := by
    have k := (count_le P i).trans (show ((i+1).primeFactors.card:ℝ)≤K by exact_mod_cast (Finset.mem_filter.mp hm).2)
    have lower : mean P/2 ≤ mean P-count P i := by linarith
    have s := sq_le_sq₀ (by linarith : 0≤mean P/2) (by linarith : 0≤mean P-count P i)
    nlinarith only [s.mpr lower]
  have card : (A.card:ℝ)*((mean P)^2/4) ≤ (M:ℝ)*mean P := by
    calc (A.card:ℝ)*((mean P)^2/4) = ∑ _i∈A,(mean P)^2/4 := by simp
         _ ≤ ∑ i∈A,(count P i-mean P)^2 := Finset.sum_le_sum one
         _ ≤ ∑ i∈Finset.range M,(count P i-mean P)^2 :=
           Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
         _ ≤ _ := variance mult
  have shrunk : (A.card:ℝ)*mean P ≤ 4*M := by
    apply (mul_le_mul_iff_left₀ posmu).mp
    nlinarith only [card]
  have tiny := (div_lt_iff₀ positive).mp ((le_max_right (2*(K:ℝ)+1) (8/ε)).trans_lt mu)
  have realhi : (M:ℝ)≤2*(N:ℝ) := by exact_mod_cast hi
  change (A.card:ℝ)≤ε*N
  apply (mul_le_mul_iff_left₀ posmu).mp
  nlinarith only [shrunk,realhi,mul_le_mul_of_nonneg_right tiny.le (Nat.cast_nonneg (α:=ℝ) N)]

/-- Candidate exponent indices with a prime Fermat core and bounded five-valuation. -/
def candidate (E r : ℕ) : Prop :=
  ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧
    4∣padicValNat 2 n ∧ (padicValNat 2 n).factorization 2=r ∧
    (2^(2^r)+1).Prime ∧ n.factorization 5≤E

theorem prime_core_density_zero (E : ℕ) {ε : ℝ} (positive : 0<ε) :
    letI := Classical.propDecidable
    ∃ T>0, ∀ N≥T, (((Finset.range N).filter (fun i => candidate E (i+1))).card : ℝ) ≤ ε*N := by
  classical
  obtain ⟨T,tp,sparse⟩ := few_factors_density_zero E positive
  refine ⟨T,tp,?_⟩
  intro N big
  apply le_trans _ (sparse N big)
  have sub : (Finset.range N).filter (fun i => candidate E (i+1)) ⊆
      (Finset.range N).filter (fun i => (i+1).primeFactors.card≤E) := by
    intro i hi
    obtain ⟨mem,cm⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨mem,?_⟩
    obtain ⟨n,h,hs,four,eq,fp,e⟩ := cm
    have bound := distinct_five_budget h hs four (eq ▸ fp)
    dsimp only at bound
    rw [eq] at bound
    have a := Nat.lt_two_pow_self (n:=(i+1).primeFactors.card)
    have b := Nat.lt_two_pow_self (n:=2^(i+1).primeFactors.card-1)
    omega
  exact_mod_cast Finset.card_le_card sub

#print axioms few_factors_density_zero
#print axioms prime_core_density_zero
end MersenneOddPeriods.Sieve
