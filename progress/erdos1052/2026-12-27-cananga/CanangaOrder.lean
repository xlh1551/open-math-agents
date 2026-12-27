import CallunaComplete
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def cngPool (b E i : ℕ) : Finset ℕ :=
  (2^(b*E)+1 : ℕ).primeFactors.filter fun r => orderOf ((-2 : ZMod r)^b) = i

noncomputable def cngBlock (b E i : ℕ) : ℕ :=
  ∏ r ∈ cngPool b E i, r

theorem cng_order {r b j : ℕ} (odd : Odd (b*j)) :
    orderOf ((-2 : ZMod r)^b) ∣ j ↔ r ∣ 2^(b*j)+1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ←pow_mul, odd.neg_pow, neg_eq_iff_eq_neg,
    ←ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_two,
    Nat.cast_one, add_eq_zero_iff_eq_neg]

theorem cng_block_pos (b E i : ℕ) : 0 < cngBlock b E i := by
  unfold cngBlock
  exact prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos

theorem cng_disjoint {b E i j : ℕ} (ne : i ≠ j) :
    Disjoint (cngPool b E i) (cngPool b E j) := by
  apply disjoint_left.mpr
  intro r hi hj
  exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem cng_union {b E j : ℕ} (odd : Odd (b*E)) (div : j ∣ E) :
    j.divisors.biUnion (cngPool b E) = (2^(b*j)+1 : ℕ).primeFactors := by
  have dv := Nat.mul_dvd_mul_left b div
  have oj := odd.of_dvd_nat dv
  have nj : j ≠ 0 := by
    have := Nat.odd_iff.mp (oj.of_dvd_nat (dvd_mul_left j b))
    omega
  ext r
  constructor
  · intro hr
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hr
    obtain ⟨hp, eq⟩ := mem_filter.mp hm
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (cng_order oj).mp ?_, Nat.succ_ne_zero _⟩
    rw [eq]
    exact (Nat.mem_divisors.mp hi).1
  · intro hr
    obtain ⟨pr, hit, _⟩ := Nat.mem_primeFactors.mp hr
    refine mem_biUnion.mpr ⟨_, Nat.mem_divisors.mpr ⟨(cng_order oj).mpr hit, nj⟩, ?_⟩
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr, hit.trans (aty_lift odd dv), Nat.succ_ne_zero _⟩, rfl⟩

#print axioms cng_order
#print axioms cng_block_pos
#print axioms cng_disjoint
#print axioms cng_union

end FiveSeedForest
