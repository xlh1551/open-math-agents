import Aster53Table

open Finset
open scoped Nat BigOperators Classical

namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

theorem axp_reduce {x m period k : ℕ} (per : x^period ≡ 1 [MOD m]) :
    x^(k % period) ≡ x^k [MOD m] := by
  have step := (per.pow (k / period)).mul_left (x^(k % period))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at step
  exact step.symm

#print axioms axp_reduce

theorem axp_survives {x p k : ℕ} (cap : k < 2^18)
    (positive : ∀ i ≤ 7, 0 < axpPeriod p i)
    (periodic : ∀ i ≤ 7, x^(axpPeriod p i) ≡ 1 [MOD p^i])
    (hit : p^7 ∣ x^k + x + 2) :
    ∀ i ≤ 7, k % axpPeriod p i ∈ axpRows x p i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [axpRows, axpPeriod]
    exact Nat.mod_one k
  | succ i ih =>
    intro upper
    let period := axpPeriod p i
    let next := axpPeriod p (i+1)
    let r := k % next
    have periods : next = period * axpStep p i := rfl
    have periodDvd : period ∣ next := ⟨axpStep p i, periods⟩
    have periodPos : 0 < period := positive i (by omega)
    have nextPos : 0 < next := positive (i+1) upper
    have rsmall : r < next := Nat.mod_lt _ nextPos
    have rcap : r < 2^18 := (Nat.mod_le _ _).trans_lt cap
    have digit : r / period < axpStep p i := by
      apply (Nat.div_lt_iff_lt_mul periodPos).mpr
      simpa only [periods, Nat.mul_comm (axpStep p i) period] using rsmall
    have digitEq : k % period + period * (r / period) = r := by
      have old : r % period = k % period := Nat.mod_mod_of_dvd _ periodDvd
      rw [← old, Nat.mod_add_div]
    have hmod : p^(i+1) ∣ x^k + x + 2 :=
      (pow_dvd_pow p upper).trans hit
    have hred : x^r ≡ x^k [MOD p^(i+1)] := axp_reduce (periodic (i+1) upper)
    have hzero := ((hred.add_right x).add_right 2).trans
      (Nat.modEq_zero_iff_dvd.mpr hmod)
    change r ∈
      ((axpRows x p i).flatMap fun a =>
        (List.range (axpStep p i)).map fun d => a + period * d).filter
        (fun a => decide (a < 2^18 ∧
          (axpPow x (p^(i+1)) 18 a + x + 2) % (p^(i+1)) = 0))
    refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨rcap, ?_⟩⟩
    · refine List.mem_flatMap.mpr ⟨k % period, ih (by omega), ?_⟩
      exact List.mem_map.mpr ⟨r / period, List.mem_range.mpr digit, digitEq⟩
    · rw [axp_pow x (p^(i+1)) 18 r rcap]
      simpa only [Nat.ModEq, Nat.zero_mod] using
        (((Nat.mod_modEq (x^r) (p^(i+1))).add_right x).add_right 2).trans hzero

#print axioms axp_survives

theorem axp_exclude {s t p k : ℕ} (sm : s ∈ crlLabels 53)
    (lo : yrrLevel s ≤ t) (hi : t < 28) (pm : p ∈ crlLabels 53)
    (pos : 0 < k) (cap : k < 2^18) :
    ¬ p^7 ∣ (s^(2^t))^k + s^(2^t) + 2 := by
  intro hit
  let x := angResidue s (p^7) t
  have fromTable := axp_table s sm t (mem_Ico.mpr ⟨lo, hi⟩) p pm
  change (if s = p then x % p = 0 ∧ 2 % p ≠ 0 else axpRows x p 7 = [] ∧
    ∀ i ∈ Icc 0 7, 0 < axpPeriod p i ∧ axpPeriod p i < 2^64 ∧
      axpPow x (p^i) 64 (axpPeriod p i) = 1 % (p^i)) at fromTable
  have represent : x ≡ s^(2^t) [MOD p^7] := by
    dsimp only [x]
    rw [ang_residue]
    exact Nat.mod_modEq _ _
  have hmod := (((represent.pow k).add represent).add_right 2).trans
    (Nat.modEq_zero_iff_dvd.mpr hit)
  by_cases same : s = p
  · rw [if_pos same] at fromTable
    have hprime := hmod.of_dvd (pow_dvd_pow p (by decide : 1 ≤ 7))
    rw [pow_one] at hprime
    have hx : x ≡ 0 [MOD p] := by simpa only [Nat.ModEq, Nat.zero_mod] using fromTable.1
    have hsum := (((hx.pow k).add hx).add_right 2).symm.trans hprime
    rw [zero_pow (Nat.ne_of_gt pos), zero_add, zero_add] at hsum
    apply fromTable.2
    simpa only [Nat.ModEq, Nat.zero_mod] using hsum
  · rw [if_neg same] at fromTable
    have checked (i : ℕ) (bound : i ≤ 7) :=
      fromTable.2 i (mem_Icc.mpr ⟨Nat.zero_le _, bound⟩)
    have survive := axp_survives cap (fun i bound => (checked i bound).1) (by
      intro i bound
      have test := checked i bound
      exact (axp_pow x (p^i) 64 (axpPeriod p i) test.2.1).symm.trans test.2.2)
      (Nat.modEq_zero_iff_dvd.mp hmod) 7 (by decide)
    simp only [fromTable.1, List.not_mem_nil] at survive

#print axioms axp_exclude

end FiveSeedForest
