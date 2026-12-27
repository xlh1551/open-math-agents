import CotinusEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r : ℕ} {S W : Finset ℕ}

def ctiY (b : Bool) (q : ℕ) : ℚ := ((q:ℚ)-ctiC b q)/(q+1)
def ctiBoost (b : Bool) (q : ℕ) : ℚ := (q:ℚ)/(q-ctiC b q)
def ctiFactor (b : Bool) (q : ℕ) : ℚ := ctiL b ^ branchCost q * ctiY b q

theorem cti_pos (b : Bool) (h : 1 < q) : 0 < (q:ℚ)-ctiC b q :=
  sub_pos.mpr ((cti_unit b q).2.trans_lt (by exact_mod_cast h))

theorem cti_y_pos (b : Bool) (h : 1 < q) : 0 < ctiY b q :=
  div_pos (cti_pos b h) (by positivity)

theorem cti_y_le (b : Bool) (q : ℕ) : ctiY b q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(cti_unit b q).1])

theorem cti_factor_pos (b : Bool) (h : 1 < q) : 0 < ctiFactor b q :=
  mul_pos (pow_pos (zero_lt_one.trans_le (cti_rate b)) _) (cti_y_pos b h)

theorem cti_boost (b : Bool) (h : 1 < q) : 1 ≤ ctiBoost b q :=
  (one_le_div (cti_pos b h)).mpr (sub_le_self _ (cti_unit b q).1)

theorem cti_step (b : Bool) (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (dv : q ∣ r+1)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    1 ≤ ctiFactor b r * ctiBoost b q := by
  obtain ⟨k, eq⟩ := dv
  have edge := mul_le_mul_of_nonneg_left (cti_edge b D C rm qm eq least)
    (by positivity : (0:ℚ) ≤ q)
  have cast : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have pos := cti_pos b (ced_spec D (C.1 qm)).1.one_lt
  unfold ctiFactor ctiY ctiBoost
  rw [←mul_div_assoc (ctiL b ^ branchCost r), div_mul_div_comm, one_le_div (mul_pos (by positivity) pos)]
  -- Keep the parent coefficient and branch cost indexed by the original natural.
  rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [cast]]
  linarith only [edge]

theorem cti_cancel (b : Bool) (h : 1 < q) :
    ctiFactor b q * ctiBoost b q = ctiL b ^ branchCost q * ((q:ℚ)/(q+1)) := by
  unfold ctiFactor ctiY ctiBoost
  rw [mul_assoc, div_mul_div_comm, mul_comm ((q:ℚ)-ctiC b q),
    mul_div_mul_right _ _ (cti_pos b h).ne']

/-- The weighted product on the terminals is a lower bound for the forest ratio
multiplied by the weight of every dyadic occurrence in the forest. -/
theorem cti_weight (b : Bool) (D : Data n S) (C : chrClosed n S W) :
    (∏ r ∈ arn_terminals W, ctiFactor b r) ≤
      ctiL b ^ (∑ r ∈ W, branchCost r) * arnRatio W := by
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
  have boost : (∏ r ∈ U, ctiBoost b (f r)) ≤ ∏ q ∈ W, ctiBoost b q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (cti_boost b (pr _ (cover h))))
      (fun _ h _ => cti_boost b (pr _ h))
  have pair : 1 ≤ (∏ r ∈ U, ctiFactor b r)*(∏ q ∈ W, ctiBoost b q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => (cti_factor_pos b (pr _ (inside h))).le)))
    rw [←prod_mul_distrib]
    apply one_le_prod
    intro r rm
    obtain ⟨qm, dv, least⟩ := spec r rm
    exact cti_step b D C (inside rm) qm dv least
  have split : (∏ r ∈ U, ctiFactor b r)*(∏ r ∈ L, ctiFactor b r) =
      ∏ r ∈ W, ctiFactor b r := prod_sdiff leaves
  calc
    (∏ r ∈ L, ctiFactor b r) ≤
        ((∏ r ∈ U, ctiFactor b r)*(∏ q ∈ W, ctiBoost b q))*(∏ r ∈ L, ctiFactor b r) :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => (cti_factor_pos b (pr _ (leaves h))).le) pair
    _ = (∏ r ∈ W, ctiFactor b r)*(∏ q ∈ W, ctiBoost b q) := by rw [mul_right_comm, split]
    _ = ∏ r ∈ W, ctiL b ^ branchCost r * ((r:ℚ)/(r+1)) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun _ rm => cti_cancel b (pr _ rm)
    _ = _ := by unfold arnRatio; rw [prod_mul_distrib, prod_pow_eq_pow_sum]

#print axioms cti_pos
#print axioms cti_y_pos
#print axioms cti_y_le
#print axioms cti_factor_pos
#print axioms cti_boost
#print axioms cti_step
#print axioms cti_cancel
#print axioms cti_weight

end FiveSeedForest
