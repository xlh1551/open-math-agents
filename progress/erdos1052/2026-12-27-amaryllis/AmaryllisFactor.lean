import AlyssumComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M n p : ℕ}

noncomputable def amyPrimes (M n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => ¬p∣M

def amyRatio (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)

noncomputable def amyF (M n : ℕ) : ℚ :=
  ∏ p∈amyPrimes M n,amyRatio p

theorem amy_prime (hp : p∈amyPrimes M n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

theorem amy_ratio_one (pp : p.Prime) : 1≤amyRatio p := by
  have lo : (1:ℚ)<p := by exact_mod_cast pp.one_lt
  exact (le_div_iff₀ (sub_pos.mpr lo)).mpr (by linarith)

theorem amy_one (M n : ℕ) : 1≤amyF M n :=
  one_le_prod fun _ hp => amy_ratio_one (amy_prime hp)

theorem amy_recip (M n : ℕ) :
    (∏ p∈amyPrimes M n,(1-(1:ℚ)/p))*amyF M n=1 := by
  rw [amyF,←prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have lo : (1:ℚ)<p := by exact_mod_cast (amy_prime hp).one_lt
  have pos : (0:ℚ)<p := by linarith
  unfold amyRatio
  field_simp [(sub_pos.mpr lo).ne']

theorem amy_identity (mp : 0<M) (np : 0<n) :
    amyF M n*alyEuler (M*n)=alyEuler M := by
  have dis : Disjoint M.primeFactors (amyPrimes M n) := by
    apply disjoint_left.mpr
    intro p hp h
    exact (mem_filter.mp h).2 (Nat.dvd_of_mem_primeFactors hp)
  have split : (M*n).primeFactors=M.primeFactors∪amyPrimes M n := by
    rw [Nat.primeFactors_mul mp.ne' np.ne']
    ext p
    simp only [amyPrimes,mem_union,mem_filter]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      by_cases dv : p∣M
      · exact Or.inl ((Nat.prime_of_mem_primeFactors h).mem_primeFactors dv mp.ne')
      exact Or.inr ⟨h,dv⟩
    · exact fun h => h.imp_right And.left
  unfold alyEuler
  rw [split,prod_union dis,←mul_assoc,mul_comm (amyF M n),mul_assoc,
    mul_comm (amyF M n),amy_recip,mul_one]

#print axioms amy_prime
#print axioms amy_ratio_one
#print axioms amy_one
#print axioms amy_recip
#print axioms amy_identity

end FiveSeedForest
