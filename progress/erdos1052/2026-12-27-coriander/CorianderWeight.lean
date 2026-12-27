import CorianderEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r : ℕ} {S W : Finset ℕ}

def cdrY (b : Bool) (q : ℕ) : ℚ := ((q:ℚ)-cdrC b q)/(q+1)
def cdrBoost (b : Bool) (q : ℕ) : ℚ := (q:ℚ)/(q-cdrC b q)
def cdrFactor (b : Bool) (q : ℕ) : ℚ := cdrL b ^ branchCost q * cdrY b q

theorem cdr_pos (b : Bool) (h : 1 < q) : 0 < (q:ℚ)-cdrC b q :=
  sub_pos.mpr ((cdr_unit b q).2.trans_lt (by exact_mod_cast h))

theorem cdr_y_pos (b : Bool) (h : 1 < q) : 0 < cdrY b q :=
  div_pos (cdr_pos b h) (by positivity)

theorem cdr_y_le (b : Bool) (q : ℕ) : cdrY b q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(cdr_unit b q).1])

theorem cdr_factor_pos (b : Bool) (h : 1 < q) : 0 < cdrFactor b q :=
  mul_pos (pow_pos (zero_lt_one.trans_le (cdr_rate b)) _) (cdr_y_pos b h)

theorem cdr_boost (b : Bool) (h : 1 < q) : 1 ≤ cdrBoost b q :=
  (one_le_div (cdr_pos b h)).mpr (sub_le_self _ (cdr_unit b q).1)

theorem cdr_step (b : Bool) (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (dv : q ∣ r+1)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    1 ≤ cdrFactor b r * cdrBoost b q := by
  obtain ⟨k, eq⟩ := dv
  have edge := mul_le_mul_of_nonneg_left (cdr_edge b D C rm qm eq least)
    (by positivity : (0:ℚ) ≤ q)
  have cast : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have pos := cdr_pos b (ced_spec D (C.1 qm)).1.one_lt
  unfold cdrFactor cdrY cdrBoost
  rw [←mul_div_assoc (cdrL b ^ branchCost r), div_mul_div_comm, one_le_div (mul_pos (by positivity) pos)]
  -- Keep the parent coefficient and branch cost indexed by the original natural.
  rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [cast]]
  linarith only [edge]

theorem cdr_cancel (b : Bool) (h : 1 < q) :
    cdrFactor b q * cdrBoost b q = cdrL b ^ branchCost q * ((q:ℚ)/(q+1)) := by
  unfold cdrFactor cdrY cdrBoost
  rw [mul_assoc, div_mul_div_comm, mul_comm ((q:ℚ)-cdrC b q),
    mul_div_mul_right _ _ (cdr_pos b h).ne']

/-- The weighted product on the terminals is a lower bound for the forest ratio
multiplied by the weight of every dyadic occurrence in the forest. -/
theorem cdr_weight (b : Bool) (D : Data n S) (C : chrClosed n S W) :
    (∏ r ∈ arn_terminals W, cdrFactor b r) ≤
      cdrL b ^ (∑ r ∈ W, branchCost r) * arnRatio W := by
  have pr (r : ℕ) (h : r ∈ W) : 1 < r := (ced_spec D (C.1 h)).1.one_lt
  let L := arn_terminals W
  let U := W \ L
  have leaves : L ⊆ W := filter_subset _ _
  have inside : U ⊆ W := sdiff_subset
  obtain ⟨f, inj, spec⟩ := chr_injection D C.1
  have cover : U.image f ⊆ W := by
    intro q qm
    obtain ⟨r, rm, rfl⟩ := mem_image.mp qm
    exact (spec r rm).1
  have boost : (∏ r ∈ U, cdrBoost b (f r)) ≤ ∏ q ∈ W, cdrBoost b q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (cdr_boost b (pr _ (cover h))))
      (fun _ h _ => cdr_boost b (pr _ h))
  have pair : 1 ≤ (∏ r ∈ U, cdrFactor b r)*(∏ q ∈ W, cdrBoost b q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => (cdr_factor_pos b (pr _ (inside h))).le)))
    rw [←prod_mul_distrib]
    apply one_le_prod
    intro r rm
    obtain ⟨qm, dv, least⟩ := spec r rm
    exact cdr_step b D C (inside rm) qm dv least
  have split : (∏ r ∈ U, cdrFactor b r)*(∏ r ∈ L, cdrFactor b r) =
      ∏ r ∈ W, cdrFactor b r := prod_sdiff leaves
  calc
    (∏ r ∈ L, cdrFactor b r) ≤
        ((∏ r ∈ U, cdrFactor b r)*(∏ q ∈ W, cdrBoost b q))*(∏ r ∈ L, cdrFactor b r) :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => (cdr_factor_pos b (pr _ (leaves h))).le) pair
    _ = (∏ r ∈ W, cdrFactor b r)*(∏ q ∈ W, cdrBoost b q) := by rw [mul_right_comm, split]
    _ = ∏ r ∈ W, cdrL b ^ branchCost r * ((r:ℚ)/(r+1)) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun _ rm => cdr_cancel b (pr _ rm)
    _ = _ := by unfold arnRatio; rw [prod_mul_distrib, prod_pow_eq_pow_sum]

#print axioms cdr_pos
#print axioms cdr_y_pos
#print axioms cdr_y_le
#print axioms cdr_factor_pos
#print axioms cdr_boost
#print axioms cdr_step
#print axioms cdr_cancel
#print axioms cdr_weight

end FiveSeedForest
