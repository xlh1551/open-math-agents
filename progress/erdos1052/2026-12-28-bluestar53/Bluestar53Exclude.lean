import Bluestar53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {s t i k l p : ℕ}

/-- The first base is a power of the dyadic residue, with exponent 1
or k. Both it and its kth power inherit the checked periods. -/
theorem bst_exclude (sm : s ∈ crlLabels 53) (tm : t ∈ Ico (yrrLevel s) 28)
    (im : i ∈ Ico 1 3) (km : k ∈ bstPrimes s t i) (pm : p ∈ crlLabels 53)
    (lp : 0 < l) (cap : l ≤ bstCap s t i k) :
    ¬p^7 ∣ bflEval (bstBase s t i k) ((bstBase s t i k)^k) l := by
  intro hit
  let z := angResidue s (p^7) t
  let x := axpPow z (p^7) 9 (k^(i-1))
  let y := axpPow x (p^7) 9 k
  obtain ⟨small,exponent,width⟩ := bst_bits sm tm im km
  have dyad : z ≡ s^(2^t) [MOD p^7] := by
    dsimp only [z]
    rw [ang_residue]
    exact Nat.mod_modEq _ _
  have first : x ≡ z^(k^(i-1)) [MOD p^7] := by
    dsimp only [x]
    rw [axp_pow z (p^7) 9 (k^(i-1)) exponent]
    exact Nat.mod_modEq _ _
  have rep : x ≡ bstBase s t i k [MOD p^7] :=
    first.trans (dyad.pow (k^(i-1)))
  have power : y ≡ x^k [MOD p^7] := by
    dsimp only [y]
    rw [axp_pow x (p^7) 9 k small]
    exact Nat.mod_modEq _ _
  have reduced : bflEval x y l ≡ 0 [MOD p^7] :=
    (bfl_eval rep (power.trans (rep.pow k)) l).trans (Nat.modEq_zero_iff_dvd.mpr hit)
  have base := axp_table s sm t tm p pm
  change (if s = p then z % p = 0 ∧ 2 % p ≠ 0 else axpRows z p 7 = [] ∧
    ∀ j ∈ Icc 0 7, 0 < axpPeriod p j ∧ axpPeriod p j < 2^64 ∧
      axpPow z (p^j) 64 (axpPeriod p j) = 1 % (p^j)) at base
  by_cases same : s = p
  · rw [if_pos same] at base
    have pk : k.Prime := (mem_filter.mp km).2.2
    have vanish : z ≡ 0 [MOD p] := by simpa only [Nat.ModEq,Nat.zero_mod] using base.1
    have dv : p ∣ p^7 := dvd_pow_self p (by decide : (7:ℕ) ≠ 0)
    have zero := (first.of_dvd dv).trans (vanish.pow (k^(i-1)))
    rw [zero_pow (pow_ne_zero _ pk.ne_zero)] at zero
    have diag : x % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp zero)
    exact bfl_same ⟨diag,base.2⟩ power pk.ne_zero lp.ne' reduced
  rw [if_neg same] at base
  have periods (j : ℕ) (hj : j ≤ 5) : 0 < axpPeriod p j ∧
      x^(axpPeriod p j) ≡ 1 [MOD p^j] ∧ y^(axpPeriod p j) ≡ 1 [MOD p^j] := by
    obtain ⟨pos,_,per⟩ := bfl_periods first base.2 j hj
    exact ⟨pos,per,bfl_period per (power.of_dvd (pow_dvd_pow p (by omega : j ≤ 7)))⟩
  have empty : bstRows x y p (bstCap s t i k) 5 = [] :=
    bst_table sm im t tm k km p (mem_erase.mpr ⟨Ne.symm same,pm⟩)
  have row := bst_survives cap width periods reduced 5 (by decide)
  simp only [empty,List.not_mem_nil] at row

#print axioms bst_exclude

theorem bst_test : bstTest := by
  intro s sm t tm i im k km p pm l lp cap
  exact bst_exclude sm tm im km pm lp cap

#print axioms bst_test

end FiveSeedForest
