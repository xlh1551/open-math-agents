import Bellflower53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {s t k l p x y : ℕ}

/-- At the base prime the two reduced bases vanish modulo p.
Both exponents are positive, so the tested expression is 2 modulo p. -/
theorem bfl_same (diag : x % p = 0 ∧ 2 % p ≠ 0)
    (power : y ≡ x^k [MOD p^7]) (kp : k ≠ 0) (lp : l ≠ 0) :
    ¬(bflEval x y l ≡ 0 [MOD p^7]) := by
  intro hit
  have dv : p ∣ p^7 := dvd_pow_self p (by decide : (7:ℕ) ≠ 0)
  have hx : x ≡ 0 [MOD p] := by simpa only [Nat.ModEq,Nat.zero_mod] using diag.1
  have hy := (power.of_dvd dv).trans (hx.pow k)
  rw [zero_pow kp] at hy
  have zero := (bfl_eval hx hy l).symm.trans (hit.of_dvd dv)
  apply diag.2
  simpa only [bflEval,zero_pow lp,zero_add,one_mul,Nat.ModEq,Nat.zero_mod] using zero

#print axioms bfl_same

/-- The checked periods of the original dyadic power suffice for both
variables. The second base uses the same periods by bfl_period. -/
theorem bfl_periods (power : y ≡ x^k [MOD p^7])
    (table : ∀ i ∈ Icc 0 7, 0 < axpPeriod p i ∧ axpPeriod p i < 2^64 ∧
      axpPow x (p^i) 64 (axpPeriod p i) = 1 % (p^i)) :
    ∀ i ≤ 5, 0 < axpPeriod p i ∧
      x^(axpPeriod p i) ≡ 1 [MOD p^i] ∧ y^(axpPeriod p i) ≡ 1 [MOD p^i] := by
  intro i bound
  have le : i ≤ 7 := by omega
  obtain ⟨pos,small,test⟩ := table i (mem_Icc.mpr ⟨Nat.zero_le _,le⟩)
  have hx : x^(axpPeriod p i) ≡ 1 [MOD p^i] :=
    (axp_pow x (p^i) 64 (axpPeriod p i) small).symm.trans test
  exact ⟨pos,hx,bfl_period hx (power.of_dvd (pow_dvd_pow p le))⟩

#print axioms bfl_periods

/-- Map a hypothetical hit to the small representatives, using the
same two base residues throughout all five levels of the search. -/
theorem bfl_exclude (sm : s ∈ crlLabels 53) (tm : t ∈ Ico (yrrLevel s) 28)
    (km : k ∈ bflPrimes s t) (pm : p ∈ crlLabels 53)
    (lt : k < l) (cap : l ≤ bflCap s t k) :
    ¬p^7 ∣ (((s^(2^t))^k)^l+1)*(s^(2^t)+1) + ((s^(2^t))^k+1)*((s^(2^t))^l+1) := by
  intro hit
  let x := angResidue s (p^7) t
  let y := axpPow x (p^7) 6 k
  obtain ⟨small,width⟩ := bfl_bits sm tm km
  have rep : x ≡ s^(2^t) [MOD p^7] := by
    dsimp only [x]
    rw [ang_residue]
    exact Nat.mod_modEq _ _
  have power : y ≡ x^k [MOD p^7] := by
    dsimp only [y]
    rw [axp_pow x (p^7) 6 k small]
    exact Nat.mod_modEq _ _
  have reduced : bflEval x y l ≡ 0 [MOD p^7] :=
    (bfl_eval rep (power.trans (rep.pow k)) l).trans (Nat.modEq_zero_iff_dvd.mpr hit)
  have base := axp_table s sm t tm p pm
  change (if s = p then x % p = 0 ∧ 2 % p ≠ 0 else axpRows x p 7 = [] ∧
    ∀ i ∈ Icc 0 7, 0 < axpPeriod p i ∧ axpPeriod p i < 2^64 ∧
      axpPow x (p^i) 64 (axpPeriod p i) = 1 % (p^i)) at base
  by_cases same : s = p
  · rw [if_pos same] at base
    have pk := (mem_filter.mp km).2.2
    exact bfl_same base power pk.ne_zero (pk.pos.trans lt).ne' reduced
  rw [if_neg same] at base
  have empty : bflRows x y p (bflCap s t k) 5 = [] :=
    bfl_table sm t tm k km p (mem_erase.mpr ⟨Ne.symm same,pm⟩)
  have row := bfl_survives cap width (bfl_periods power base.2) reduced 5 (by decide)
  simp only [empty,List.not_mem_nil] at row

#print axioms bfl_exclude

end FiveSeedForest
