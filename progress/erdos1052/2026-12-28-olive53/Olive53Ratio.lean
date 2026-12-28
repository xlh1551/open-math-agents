import Nigella53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {u v x y a d p n L j : ℕ} {U z r : ℚ} {b : Bool} {S Y F : Finset ℕ}

/-- The pair (u,v) stores the reciprocal of the remaining target.
Cancelling common factors makes the test on its first entry sharper. -/
def olvReduce (u v : ℕ) : ℕ × ℕ :=
  let g := Nat.gcd u v
  (u/g,v/g)

theorem olv_reduce (rep : gerRep v u z) :
    gerRep (olvReduce u v).2 (olvReduce u v).1 z := by
  have left := Nat.gcd_dvd_left u v
  have right := Nat.gcd_dvd_right u v
  have pos := Nat.gcd_pos_of_pos_left v rep.1
  refine ⟨Nat.div_pos (Nat.le_of_dvd rep.1 left) pos, ?_⟩
  exact (Nat.cast_div_div_div_cancel_right left right).trans rep.2

theorem olv_start (target : gerRep a d U) (price : gerRep x y r) (rp : 0 < r) :
    gerRep (olvReduce (x*d) (y*a)).2 (olvReduce (x*d) (y*a)).1 (U/r) := by
  have xp : 0 < x := by
    by_contra! none
    have zero : x = 0 := by omega
    have eq := price.2
    rw [zero, Nat.cast_zero, zero_div] at eq
    exact rp.ne eq
  have inv : gerRep y x r⁻¹ := ⟨xp, by rw [←price.2, inv_div]⟩
  rw [div_eq_mul_inv, mul_comm U]
  exact olv_reduce (ger_mul inv target)

/-- After taking a least prime the quotient U/r acquires the reciprocal
of p/(p+1). No lowest-terms hypothesis is needed for this update. -/
theorem olv_take (rep : gerRep v u (U/r)) (pp : 0 < p) :
    gerRep (olvReduce (u*p) (v*(p+1))).2 (olvReduce (u*p) (v*(p+1))).1
      (U / (r * nrxPart p)) := by
  have inv : gerRep (p+1) p (nrxPart p)⁻¹ := ⟨pp, by rw [nrxPart, inv_div, Nat.cast_add, Nat.cast_one]⟩
  rw [← div_div, div_eq_mul_inv (U/r)]
  exact olv_reduce (ger_mul rep inv)

/-- The exact denominator and two-tier bounds at an arbitrary continuation
state, already divided by the running ratio. -/
def olvBound (L j u : ℕ) (z : ℚ) : Prop :=
  ∀ R H k : ℕ, 0 < R → u * R^(j-k) ≤ 2^H → kdnFits H k →
    k < j ∧ nrxPart L^(j-(k+1)) * nrxPart R^(k+1) ≤ z * (1+1/2^500)

theorem olv_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (tail : nerTail b (kdnM n S) (kdnOutside n S b) Y L j r F)
    (rep : gerRep v u (kdnU n S b / r)) :
    olvBound L j u (kdnU n S b / r) := by
  obtain ⟨sub, ratio, _, budget, lo⟩ := tail
  subst r
  have cap := kdn_fraction rep.1 rep.2.symm
  obtain ⟨_, strict, price⟩ := kdn_complete D large shape ha hb sub lo
  have rp := (kdn_positive D b).trans strict
  have rem : kdnM n S - ((∑ q ∈ Y, branchCost q) + (if b then 6 else 0) + 5) = j := by
    omega
  rw [rem] at price
  intro R H k pos bound fit
  obtain ⟨more, upper⟩ := price R H k pos ((Nat.mul_le_mul_right _ cap).trans bound) fit
  refine ⟨more, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ rp, mul_comm]
  exact upper

#print axioms olv_reduce
#print axioms olv_start
#print axioms olv_take
#print axioms olv_bound

end FiveSeedForest
