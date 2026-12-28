import Kerria53Tail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n w k t : ℕ} {S : Finset ℕ} {b : Bool}

theorem kdn_fraction {a d : ℕ} {z : ℚ} (dp : 0 < d) (eq : z = (a:ℚ)/d) :
    z.den ≤ d := by
  have dv := Rat.den_dvd (a:ℤ) (d:ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, ←eq, Int.natCast_dvd_natCast] at dv
  exact Nat.le_of_dvd dp dv

/-- The entire low correction simplifies to 128/121. When w ≥ 7 the
factor 128 cancels against the dyadic denominator, even if m < 7. -/
theorem kdn_initial {m M : ℕ} (b : Bool) (cap : m ≤ w) (seven : 7 ≤ w) :
    (ecpU b m M).den ≤ 2^w := by
  have scale : (M:ℚ) / 2^m = (M * 2^(w-m) : ℕ) / (2:ℚ)^w := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_assoc, ←pow_add, Nat.sub_add_cancel cap]
  rw [ecpU, scale]
  cases b
  · rw [if_neg (by decide : false ≠ true), mul_one]
    exact kdn_fraction (a := M*2^(w-m)) (Nat.two_pow_pos _) (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have unit : (122*32*62 : ℚ)/(121*31*61) = 2^7/121 := by norm_num
  have shift : (2:ℚ)^w = 2^(w-7)*2^7 := by rw [←pow_add, Nat.sub_add_cancel seven]
  have size : 121*2^(w-7) ≤ 2^w := by
    apply (Nat.mul_le_mul_right _ (by decide : 121 ≤ 2^7)).trans
    rw [←pow_add, Nat.add_sub_of_le seven]
  apply le_trans _ size
  apply kdn_fraction (a := M*2^(w-m)) (by positivity)
  rw [if_pos rfl, unit, shift, Nat.cast_mul 121, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  field_simp

theorem kdn_cap (D : Data n S) (cost : oddCost S (sourceForest n S 2) ≤ k)
    (lim : 2*79^k ≤ 2^(w+1)) : kdnM n S ≤ w := by
  have hi := (crs_limits D (sourceForest n S 2)).2.trans
    (Nat.pow_le_pow_right (by decide : 0 < 79) cost)
  have bound : 2^(kdnM n S) < 2^(w+1) :=
    (crs_price D).2.trans_le ((Nat.mul_le_mul_left 2 hi).trans lim)
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp bound)

theorem kdn_branch (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 22)
    (ha : b = true ↔ n.factorization 11 = 2) : b = true ↔ ¬4 ∣ n.factorization 11 := by
  rw [ha]
  constructor
  · intro eq
    rw [eq]
    decide
  intro bad
  by_contra ne
  exact (by decide : ¬23 ≤ 22) ((haw_complete D large shape ne bad).trans cost)

/-- A common cutoff estimate for both surviving branches. In the low
case the counted primes exclude the two known factors 31 and 61. -/
theorem kdn_reserve (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 22)
    (ha : b = true ↔ n.factorization 11 = 2)
    (cap : kdnM n S ≤ w) (seven : 7 ≤ w) (fit : kdnFits (w+t*(w-5-k)) k) :
    k < ((kdnOutside n S b).filter fun q => 2^t ≤ q).card := by
  have hb := kdn_branch D large shape cost ha
  have sub : ∅ ⊆ kdnOutside n S b := empty_subset _
  have budget := kdn_budget D hb sub
  rw [sdiff_empty, sum_empty] at budget
  have count : (kdnOutside n S b \ ∅).card ≤ w-5 := by rw [sdiff_empty]; omega
  have small : (kdnU n S b / arnRatio ∅).den * (2^t)^(w-5-k) ≤ 2^(w+t*(w-5-k)) := by
    rw [show arnRatio ∅ = 1 from prod_empty, div_one, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (kdn_initial b cap seven)
  have many := kdn_large D large shape ha hb sub count (Nat.two_pow_pos t) small fit
  rwa [sdiff_empty] at many

theorem kdn_cost (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 14) :
    15 + (if n.factorization 11 = 2 then 2 else 0) ≤ (crdOutside n S \ S).card := by
  let b := decide (n.factorization 11 = 2)
  have ha : b = true ↔ n.factorization 11 = 2 := decide_eq_true_iff
  have small := cost.trans (by decide : 14 ≤ 22)
  have cap : kdnM n S ≤ 89 := kdn_cap D cost (by decide)
  have many := kdn_reserve (k:=14) (t:=0) D large shape small ha cap (by decide)
    (by unfold kdnFits; decide +kernel)
  have num : 15 ≤ (kdnOutside n S b).card := many.trans_le (card_le_card (filter_subset _ _))
  have drop : clvDrop b ⊆ crdOutside n S \ S :=
    (ecp_drop D (kdn_branch D large shape small ha)).trans sdiff_subset
  have size : (clvDrop b).card = (if n.factorization 11 = 2 then 2 else 0) := by
    by_cases ex : n.factorization 11 = 2
    · rw [ha.mpr ex, if_pos ex]; decide
    have off : b = false := by simp [b, ex]
    rw [off, if_neg ex]; decide
  rw [←card_sdiff_add_card_eq_card drop, ←size]
  exact Nat.add_le_add_right num _

theorem kdn_twelve (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 12) :
    12 ≤ (eucBig n S 11).card ∧ 11 ≤ (eucBig n S 23).card ∧
    10 ≤ (eucBig n S 47).card ∧ 9 ≤ (eucBig n S 95).card := by
  let b := decide (n.factorization 11 = 2)
  have ha : b = true ↔ n.factorization 11 = 2 := decide_eq_true_iff
  have cap : kdnM n S ≤ 76 := kdn_cap D cost (by decide)
  have all (k t : ℕ) (fit : kdnFits (76+t*(76-5-k)) k) : k+1 ≤ (eucBig n S t).card := by
    have hit := kdn_reserve D large shape (cost.trans (by decide : 12 ≤ 22)) ha cap (by decide) fit
    exact hit.trans_le (card_le_card (filter_subset_filter _ sdiff_subset))
  exact ⟨all 11 11 (by unfold kdnFits; decide +kernel), all 10 23 (by unfold kdnFits; decide +kernel),
    all 9 47 (by unfold kdnFits; decide +kernel), all 8 95 (by unfold kdnFits; decide +kernel)⟩

#print axioms kdn_fraction
#print axioms kdn_initial
#print axioms kdn_cap
#print axioms kdn_branch
#print axioms kdn_reserve
#print axioms kdn_cost
#print axioms kdn_twelve

end FiveSeedForest
