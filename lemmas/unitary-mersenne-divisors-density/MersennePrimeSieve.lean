import MersenneOddPrimitivePeriods
import Mathlib.NumberTheory.SumPrimeReciprocals

namespace MersenneOddPeriods.Sieve

noncomputable def mean (P : Finset Nat.Primes) : ℝ := ∑ p∈P,1/(p:ℝ)
def modulus (P : Finset Nat.Primes) : ℕ := ∏ p∈P,(p:ℕ)
noncomputable def hit (p i : ℕ) : ℝ := if p∣i+1 then 1 else 0
noncomputable def count (P : Finset Nat.Primes) (i : ℕ) : ℝ := ∑ p∈P,hit p i

theorem large_mean (B : ℝ) : ∃ P : Finset Nat.Primes, B < mean P := by
  by_contra! no
  apply Nat.Primes.not_summable_one_div
  exact summable_of_sum_le (fun p => by positivity) no

private theorem sum_hit {d N : ℕ} (dv : d∣N) : ∑ i∈Finset.range N,hit d i=(N:ℝ)/d := by
  simp only [hit,Finset.sum_boole,Nat.card_multiples]
  by_cases nz : d=0
  · simp [nz]
  · exact Nat.cast_div dv (by exact_mod_cast nz)

private theorem pair_bound {P : Finset Nat.Primes} {N : ℕ} (md : modulus P∣N)
    {p q : Nat.Primes} (hp : p∈P) (hq : q∈P) :
    ∑ i∈Finset.range N,hit p i*hit q i ≤ (N:ℝ)*(1/(p:ℝ))*(1/(q:ℝ)) + (if q=p then (N:ℝ)/p else 0) := by
  have pd : (p:ℕ)∣N := (Finset.dvd_prod_of_mem (fun t : Nat.Primes => (t:ℕ)) hp).trans md
  have qd : (q:ℕ)∣N := (Finset.dvd_prod_of_mem (fun t : Nat.Primes => (t:ℕ)) hq).trans md
  by_cases same : q=p
  · subst q
    simp only [if_true]
    have eq (i : ℕ) : hit p i*hit p i=hit p i := by simp [hit]
    simp_rw [eq]
    rw [sum_hit pd]
    have non : 0≤(N:ℝ)*(1/(p:ℝ))*(1/(p:ℝ)) := by positivity
    linarith
  · have co : (p:ℕ).Coprime q := p.property.coprime_iff_not_dvd.mpr (fun dv =>
      same (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp dv).symm))
    have eq (i : ℕ) : hit p i*hit q i=hit ((p:ℕ)*q) i := by
      dsimp only [hit]
      have mult : (p:ℕ)*q∣i+1 ↔ (p:ℕ)∣i+1 ∧ (q:ℕ)∣i+1 := ⟨fun z =>
        ⟨(dvd_mul_right ..).trans z,(dvd_mul_left ..).trans z⟩,fun ⟨a,b⟩ => co.mul_dvd_of_dvd_of_dvd a b⟩
      by_cases a : (p:ℕ)∣i+1 <;> by_cases b : (q:ℕ)∣i+1 <;> simp [mult,a,b]
    simp_rw [eq]
    rw [sum_hit (co.mul_dvd_of_dvd_of_dvd pd qd),if_neg same,Nat.cast_mul,add_zero]
    apply le_of_eq
    ring

/-- Exact periodic first moment and upper bound for the centered second moment. -/
theorem variance {P : Finset Nat.Primes} {N : ℕ} (md : modulus P∣N) :
    ∑ i∈Finset.range N,(count P i-mean P)^2 ≤ (N:ℝ)*mean P := by
  have first : ∑ i∈Finset.range N,count P i = (N:ℝ)*mean P := by
    unfold count mean
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [sum_hit ((Finset.dvd_prod_of_mem _ hp).trans md)]
    ring
  have second : ∑ i∈Finset.range N,(count P i)^2 ≤ (N:ℝ)*(mean P)^2+(N:ℝ)*mean P := by
    calc ∑ i∈Finset.range N,(count P i)^2 =
          ∑ p∈P,∑ q∈P,∑ i∈Finset.range N,hit p i*hit q i := by
            simp only [count,pow_two,Finset.sum_mul,Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.sum_comm]
            simp only [mul_comm]
         _ ≤ ∑ p∈P,∑ q∈P,((N:ℝ)*(1/(p:ℝ))*(1/(q:ℝ))+(if q=p then (N:ℝ)/p else 0)) :=
           Finset.sum_le_sum (fun _ hp => Finset.sum_le_sum (fun _ hq => pair_bound md hp hq))
         _ = _ := by
           simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',←Finset.mul_sum]
           have diag : (∑ p∈P,if p∈P then (N:ℝ)/(p:ℝ) else 0)=(N:ℝ)*mean P := by
             unfold mean
             rw [Finset.mul_sum]
             exact Finset.sum_congr rfl (fun p hp => by rw [if_pos hp]; ring)
           rw [diag,←Finset.sum_mul,←Finset.mul_sum]
           dsimp only [mean]
           ring
  have pol (i : ℕ) : (count P i-mean P)^2=(count P i)^2-(count P i)*(2*mean P)+(mean P)^2 := by ring
  simp_rw [pol]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,first,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  nlinarith only [second]

#print axioms variance
end MersenneOddPeriods.Sieve
