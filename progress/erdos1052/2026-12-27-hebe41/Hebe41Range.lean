import HawthornComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n s : ℕ} {S : Finset ℕ}

def hbeMin (s : ℕ) : ℕ := if s = 19 then 13 else 9

theorem hbe_cap (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ 13) :
    padicValNat 2 n + 1 - charge (sourceForest n S 2) 2 ≤ 82 := by
  let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
  have hi := (crs_limits D (sourceForest n S 2)).2.trans
    (Nat.pow_le_pow_right (by decide : 0 < 79) cost)
  have bound : 2^m < 2^83 := (crs_price D).2.trans_le
    ((Nat.mul_le_mul_left 2 hi).trans (by decide : 2*79^13 ≤ 2^83))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp bound)

theorem hbe_count (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ 13) :
    (crdOutside n S).card ≤ 82 :=
  (crd_range D).2.1.trans (hbe_cap D cost)

theorem hbe_exponent {a B k p t : ℕ} (h : 2^a ≤ B^(2^k)) (base : B ≤ 2^p)
    (less : p*2^k < t) : a < t := by
  have le := h.trans (Nat.pow_le_pow_left base (2^k))
  rw [←pow_mul] at le
  exact ((Nat.pow_le_pow_iff_right Nat.one_lt_two).mp le).trans_lt less

/-- Apply the full outside product bound before taking the binary logarithm.
The powers on the right are compared through their exponents. -/
theorem hbe_height (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ 13)
    (sm : s ∈ S) : n.factorization s < 2^89 := by
  let O := crdOutside n S
  let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
  have sub : s ∈ O := crd_cover D sm
  have pos (p : ℕ) (pm : p ∈ O) := crd_pos n pm
  have bp : 0 < 2^m := Nat.two_pow_pos _
  have num : O.card ≤ 82 := hbe_count D cost
  have aux := crd_bound O (crdPower n) pos bp (by decide : 1 ≤ 82) num (crd_range D).2.2.2
  have bd : 82*2^m ≤ 2^89 :=
    (Nat.mul_le_mul_left 82 (Nat.pow_le_pow_right Nat.zero_lt_two (hbe_cap D cost))).trans
      (by decide)
  have dp : 0 < 82*2^m := Nat.mul_pos (by decide) bp
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp sub).1
  have le : 2^(n.factorization s) ≤ (82*2^m)^(2^O.card) := calc
    _ ≤ crdPower n s := Nat.pow_le_pow_left pr.two_le _
    _ ≤ ∏ p ∈ O, crdPower n p := Nat.le_of_dvd (prod_pos pos)
      (dvd_prod_of_mem (crdPower n) sub)
    _ ≤ 82*2^m * ∏ p ∈ O, crdPower n p := Nat.le_mul_of_pos_left _ dp
    _ ≤ (82*2^m)^(2^O.card) := aux
  have less : 89*2^O.card < 2^89 :=
    (Nat.mul_le_mul_left 89 (Nat.pow_le_pow_right Nat.zero_lt_two num)).trans_lt (by decide)
  exact hbe_exponent le bd less

theorem hbe_lower (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (sm : s ∈ S) : 2^hbeMin s ∣ n.factorization s := by
  by_cases eq : s = 19
  · subst s
    exact dgt_19 D large sm
  rw [hbeMin, if_neg eq]
  by_cases ele : s = 11
  · subst s
    exact (by decide : 2^9 ∣ 2048).trans (elc_complete D large shape)
  exact deu_lift D large (mem_erase.mpr ⟨ele, sm⟩)

/-- The pure dyadic part of each repeated exponent supplies a whole
shift, including when the remaining odd multiplier exceeds one. -/
theorem hbe_range (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41) (cost : oddCost S (sourceForest n S 2) ≤ 13)
    (sm : s ∈ S) :
    ∃ j : ℕ, hbeMin s ≤ j ∧ j < 89 ∧ s^(2^j)+1 ∣ crdPower n s+1 := by
  have pm := (mem_sdiff.mp (crd_cover D sm)).1
  have nz := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd D.perfect.2.ne'
    (Nat.dvd_of_mem_primeFactors pm)
  let j := (n.factorization s).factorization 2
  have iff (k : ℕ) : 2^k ∣ n.factorization s ↔ k ≤ j :=
    Nat.prime_two.pow_dvd_iff_le_factorization nz.ne'
  have dv := (iff j).mpr le_rfl
  have hi : j < 89 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((Nat.le_of_dvd nz dv).trans_lt (hbe_height D cost sm))
  refine ⟨j, (iff _).mp (hbe_lower D large shape sm), hi, ?_⟩
  obtain ⟨u, eq⟩ := dv
  have odd : Odd u := by
    have free : ¬2 ∣ u := by
      rintro ⟨v, ev⟩
      have next : 2^(j+1) ∣ n.factorization s :=
        ⟨v, by rw [eq, ev, pow_succ, mul_assoc]⟩
      exact (Nat.not_succ_le_self j) ((iff _).mp next)
    exact Nat.odd_iff.mpr (by omega)
  have step := odd.nat_add_dvd_pow_add_pow (s^(2^j)) 1
  rw [←pow_mul, ←eq, one_pow] at step
  exact step

#print axioms hbe_cap
#print axioms hbe_count
#print axioms hbe_exponent
#print axioms hbe_height
#print axioms hbe_lower
#print axioms hbe_range

end FiveSeedForest
