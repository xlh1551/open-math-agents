import CarissaPrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q m : ℕ} {S : Finset ℕ}

-- The shifted-power argument from FiveNoFiveSourceResidues at level 8.
theorem crs_order {a : ℕ} (pr : q.Prime) (ne : q ≠ 2) (high : 256 ∣ a)
    (hit : q ∣ s^a+1) : 512 ∣ q-1 := by
  let : Fact q.Prime := ⟨pr⟩
  obtain ⟨u, rfl⟩ := high
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  rw [Nat.mul_comm 256 u, pow_mul] at v
  push_cast at v
  have neg : ((s : ZMod q)^u)^(2^8) = -1 := by
    change ((s : ZMod q)^u)^(256:ℕ) = -1
    exact add_eq_zero_iff_eq_neg.mp v
  have nz : (s : ZMod q)^u ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at neg
    simp at neg
  have full : orderOf ((s : ZMod q)^u) = 2^(8+1) := by
    apply orderOf_eq_prime_pow (p:=2) (n:=8)
    · rw [neg]
      intro eq
      have two : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -eq
      exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp two))
    rw [pow_succ, pow_mul, neg]
    norm_num
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [full] at dv
  exact dv

theorem crs_avoid (D : Data n S) (high : 256 ∣ n.factorization s)
    (qm : q ∈ S) : ¬q ∣ crdPower n s+1 := by
  intro hit
  obtain ⟨pr, ne, _⟩ := (D.repeated q).mp qm
  have many := crs_order pr ne high (s:=s) hit
  have := pr.two_le
  have small : q ≤ 79 := by
    rcases D.shape with h|h <;> rw [h] at qm <;>
      simp only [mem_insert, mem_singleton] at qm <;> omega
  omega

theorem crs_height (D : Data n S) (sm : s ∈ S.erase 11)
    (high : 256 ∣ n.factorization s) : 2^1024 ≤ crdPower n s := by
  obtain ⟨ne, mem⟩ := mem_erase.mp sm
  have base : 16 ≤ s := by
    rcases D.shape with h|h <;> rw [h] at mem <;>
      simp only [mem_insert, mem_singleton] at mem <;> omega
  have pm : s ∈ n.primeFactors := (mem_sdiff.mp (crd_cover D mem)).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  rw [show (1024:ℕ)=4*256 by decide, pow_mul]
  exact (Nat.pow_le_pow_left base 256).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd pos high))

#print axioms crs_order
#print axioms crs_avoid
#print axioms crs_height

end FiveSeedForest
