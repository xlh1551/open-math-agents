import ColumbineEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r : ℕ} {S W : Finset ℕ}

def cmbY (b : Bool) (q : ℕ) : ℚ := ((q:ℚ)-cmbC b q)/(q+1)
def cmbBoost (b : Bool) (q : ℕ) : ℚ := (q:ℚ)/(q-cmbC b q)
def cmbFactor (b : Bool) (q : ℕ) : ℚ := cmbL b ^ branchCost q * cmbY b q

theorem cmb_pos (b : Bool) (h : 1 < q) : 0 < (q:ℚ)-cmbC b q :=
  sub_pos.mpr ((cmb_unit b q).2.trans_lt (by exact_mod_cast h))

theorem cmb_y_pos (b : Bool) (h : 1 < q) : 0 < cmbY b q :=
  div_pos (cmb_pos b h) (by positivity)

theorem cmb_y_le (b : Bool) (q : ℕ) : cmbY b q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(cmb_unit b q).1])

theorem cmb_factor_pos (b : Bool) (h : 1 < q) : 0 < cmbFactor b q :=
  mul_pos (pow_pos (zero_lt_one.trans_le (cmb_rate b)) _) (cmb_y_pos b h)

theorem cmb_boost (b : Bool) (h : 1 < q) : 1 ≤ cmbBoost b q :=
  (one_le_div (cmb_pos b h)).mpr (sub_le_self _ (cmb_unit b q).1)

theorem cmb_step (b : Bool) (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (dv : q ∣ r+1)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    1 ≤ cmbFactor b r * cmbBoost b q := by
  obtain ⟨k, eq⟩ := dv
  have edge := mul_le_mul_of_nonneg_left (cmb_edge b D C rm qm eq least)
    (by positivity : (0:ℚ) ≤ q)
  have cast : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have pos := cmb_pos b (ced_spec D (C.1 qm)).1.one_lt
  unfold cmbFactor cmbY cmbBoost
  rw [←mul_div_assoc (cmbL b ^ branchCost r), div_mul_div_comm, one_le_div (mul_pos (by positivity) pos)]
  -- Keep the parent coefficient and branch cost indexed by the original natural.
  rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [cast]]
  linarith only [edge]

theorem cmb_cancel (b : Bool) (h : 1 < q) :
    cmbFactor b q * cmbBoost b q = cmbL b ^ branchCost q * ((q:ℚ)/(q+1)) := by
  unfold cmbFactor cmbY cmbBoost
  rw [mul_assoc, div_mul_div_comm, mul_comm ((q:ℚ)-cmbC b q),
    mul_div_mul_right _ _ (cmb_pos b h).ne']

/-- The weighted product on the terminals is a lower bound for the forest ratio
multiplied by the weight of every dyadic occurrence in the forest. -/
theorem cmb_weight (b : Bool) (D : Data n S) (C : chrClosed n S W) :
    (∏ r ∈ arn_terminals W, cmbFactor b r) ≤
      cmbL b ^ (∑ r ∈ W, branchCost r) * arnRatio W := by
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
  have boost : (∏ r ∈ U, cmbBoost b (f r)) ≤ ∏ q ∈ W, cmbBoost b q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (cmb_boost b (pr _ (cover h))))
      (fun _ h _ => cmb_boost b (pr _ h))
  have pair : 1 ≤ (∏ r ∈ U, cmbFactor b r)*(∏ q ∈ W, cmbBoost b q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => (cmb_factor_pos b (pr _ (inside h))).le)))
    rw [←prod_mul_distrib]
    apply one_le_prod
    intro r rm
    obtain ⟨qm, dv, least⟩ := spec r rm
    exact cmb_step b D C (inside rm) qm dv least
  have split : (∏ r ∈ U, cmbFactor b r)*(∏ r ∈ L, cmbFactor b r) =
      ∏ r ∈ W, cmbFactor b r := prod_sdiff leaves
  calc
    (∏ r ∈ L, cmbFactor b r) ≤
        ((∏ r ∈ U, cmbFactor b r)*(∏ q ∈ W, cmbBoost b q))*(∏ r ∈ L, cmbFactor b r) :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => (cmb_factor_pos b (pr _ (leaves h))).le) pair
    _ = (∏ r ∈ W, cmbFactor b r)*(∏ q ∈ W, cmbBoost b q) := by rw [mul_right_comm, split]
    _ = ∏ r ∈ W, cmbL b ^ branchCost r * ((r:ℚ)/(r+1)) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun _ rm => cmb_cancel b (pr _ rm)
    _ = _ := by unfold arnRatio; rw [prod_mul_distrib, prod_pow_eq_pow_sum]

#print axioms cmb_pos
#print axioms cmb_y_pos
#print axioms cmb_y_le
#print axioms cmb_factor_pos
#print axioms cmb_boost
#print axioms cmb_step
#print axioms cmb_cancel
#print axioms cmb_weight

end FiveSeedForest
