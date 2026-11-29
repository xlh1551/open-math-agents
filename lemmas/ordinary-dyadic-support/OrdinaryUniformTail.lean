import OrdinarySmoothTail
namespace OrdinaryDyadicSupport
open Finset

def simpleSupport (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
def repeatedSupport (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ 2 ≤ n.factorization p)
def exceptionalSupport (n : ℕ) := insert 2 (repeatedSupport n)

theorem actual_smooth_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    SmoothData (simpleSupport n) (exceptionalSupport n) := by
  have data (p : ℕ) (pm : p∈simpleSupport n) : p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 :=
    mem_filter.mp pm
  refine smooth_actual hn data ?_ (mem_insert_self ..) ?_
  · intro p pm
    rcases mem_insert.mp pm with rfl|rep
    · decide
    · exact (Nat.prime_of_mem_primeFactors (mem_filter.mp rep).1).two_le
  · intro p pm
    by_cases p2 : p=2
    · exact mem_union_right _ (mem_insert.mpr (Or.inl p2))
    by_cases exp : n.factorization p=1
    · exact mem_union_left _ (mem_filter.mpr ⟨pm,p2,exp⟩)
    have pp := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨pm,p2,by omega⟩))

theorem exceptional_card (n : ℕ) : (exceptionalSupport n).card = (repeatedSupport n).card+1 :=
  card_insert_of_notMem (fun hp => (mem_filter.mp hp).2.1 rfl)

/-- Here r counts odd prime factors of n occurring at least twice. Neither
their identities nor their individual exponents enter the bound. -/
theorem actual_smooth_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (j : ℕ) :
    (below (simpleSupport n) j).card  ≤  j*((j+3)^((repeatedSupport n).card+1)+j+2) := by
  simpa only [exceptional_card] using smooth_count (actual_smooth_data hn) j

theorem actual_smooth_tail {n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (large : 3*((repeatedSupport n).card+2) ≤ j) :
    tail (simpleSupport n) j  ≤  smoothBound ((repeatedSupport n).card+2) j := by
  have eq : (exceptionalSupport n).card+1=(repeatedSupport n).card+2 := by rw [exceptional_card]
  simpa only [eq] using smooth_reciprocal_tail (actual_smooth_data hn)
    (show (exceptionalSupport n).Nonempty from ⟨2,mem_insert_self ..⟩) (j:=j) (by rwa [eq])

private theorem smooth_decreasing {d j : ℕ} (big : 3*d ≤ j) : smoothBound d (j+1) ≤ smoothBound d j := by
  have step : 2*(((j:ℚ)+4)+1)^d  ≤  3*((j:ℚ)+4)^d := by exact_mod_cast polynomial_ratio (j+4) d (by omega)
  unfold smoothBound
  push_cast
  rw [pow_succ (2:ℚ) j,show (j:ℚ)+1+4=(j+4)+1 by ring]
  field_simp
  nlinarith only [step,pow_nonneg (show 0 ≤ (j:ℚ)+4 by positivity) d]

def uniformCutoff (r D : ℕ) :=
  let d := r+2
  let j := 3*(d+1)
  j+8*D*(j+4)^(d+1)

/-- Fixing the number of repeated odd primes gives an effective uniform
reciprocal-tail threshold over all unitary perfect integers. -/
theorem uniform_small {n r D j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rank : (repeatedSupport n).card ≤ r) (dp : 0<D) (large : uniformCutoff r D ≤ j) :
    tail (simpleSupport n) j < 1/(D:ℚ) := by
  let d := r+2
  let a := 3*(d+1)
  have lim : a+8*D*(a+4)^(d+1) ≤ j := large
  have base : a ≤ j := by omega
  have decr (i : ℕ) (ai : a ≤ i) : smoothBound (d+1) i  ≤  smoothBound (d+1) a := by
    induction i, ai using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (smooth_decreasing hi).trans ih
  have rankle : (repeatedSupport n).card+2 ≤ d := by dsimp [d];omega
  have first := actual_smooth_tail hn (j:=j) (by dsimp [a,d] at base;omega)
  have cmp : smoothBound ((repeatedSupport n).card+2) j ≤ smoothBound d j := by
    unfold smoothBound
    have pos : (0:ℚ) ≤ j := by positivity
    have low : (1:ℚ) ≤ j+4 := by linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ low rankle) (by norm_num)) (by positivity)
  refine (first.trans cmp).trans_lt ?_
  have factor : smoothBound d j*((j:ℚ)+4)=smoothBound (d+1) j := by unfold smoothBound;rw [pow_succ];ring
  have top : smoothBound (d+1) a ≤ 8*((a:ℚ)+4)^(d+1) := by
    unfold smoothBound
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have cap := (decr j base).trans top
  rw [←factor] at cap
  have ej : 8*D*(a+4)^(d+1) ≤ j := by omega
  have jq : 8*(D:ℚ)*((a:ℚ)+4)^(d+1) ≤ j := by exact_mod_cast ej
  have Dr : 0<(D:ℚ) := by exact_mod_cast dp
  rw [lt_div_iff₀ Dr]
  by_contra! bad
  have A := mul_le_mul_of_nonneg_right bad (show 0 ≤ (j:ℚ)+4 by positivity)
  have B := mul_le_mul_of_nonneg_right cap Dr.le
  nlinarith only [A,B,jq]

#print axioms actual_smooth_count
#print axioms uniform_small
end OrdinaryDyadicSupport
