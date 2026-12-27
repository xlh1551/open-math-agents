import ChrysanthemumEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r : ℕ} {S W : Finset ℕ}

def chrY (b : Bool) (q : ℕ) : ℚ := ((q:ℚ)-chrC b q)/(q+1)
def chrBoost (b : Bool) (q : ℕ) : ℚ := (q:ℚ)/(q-chrC b q)
def chrFactor (b : Bool) (q : ℕ) : ℚ := chrL b ^ branchCost q * chrY b q

theorem chr_pos (b : Bool) (h : 1 < q) : 0 < (q:ℚ)-chrC b q :=
  sub_pos.mpr ((chr_unit b q).2.trans_lt (by exact_mod_cast h))

theorem chr_y_pos (b : Bool) (h : 1 < q) : 0 < chrY b q :=
  div_pos (chr_pos b h) (by positivity)

theorem chr_y_le (b : Bool) (q : ℕ) : chrY b q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(chr_unit b q).1])

theorem chr_factor_pos (b : Bool) (h : 1 < q) : 0 < chrFactor b q :=
  mul_pos (pow_pos (zero_lt_one.trans_le (chr_rate b)) _) (chr_y_pos b h)

theorem chr_boost (b : Bool) (h : 1 < q) : 1 ≤ chrBoost b q :=
  (one_le_div (chr_pos b h)).mpr (sub_le_self _ (chr_unit b q).1)

theorem chr_step (b : Bool) (D : Data n S) (C : chrClosed n S W)
    (rm : r ∈ W) (qm : q ∈ W) (dv : q ∣ r+1)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) :
    1 ≤ chrFactor b r * chrBoost b q := by
  obtain ⟨k, eq⟩ := dv
  have edge := mul_le_mul_of_nonneg_left (chr_edge b D C rm qm eq least)
    (by positivity : (0:ℚ) ≤ q)
  have cast : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have pos := chr_pos b (ced_spec D (C.1 qm)).1.one_lt
  unfold chrFactor chrY chrBoost
  rw [←mul_div_assoc (chrL b ^ branchCost r), div_mul_div_comm, one_le_div (mul_pos (by positivity) pos)]
  -- Keep the parent coefficient and branch cost indexed by the original natural.
  rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [cast]]
  linarith only [edge]

theorem chr_cancel (b : Bool) (h : 1 < q) :
    chrFactor b q * chrBoost b q = chrL b ^ branchCost q * ((q:ℚ)/(q+1)) := by
  unfold chrFactor chrY chrBoost
  rw [mul_assoc, div_mul_div_comm, mul_comm ((q:ℚ)-chrC b q),
    mul_div_mul_right _ _ (chr_pos b h).ne']

/-- The weighted product on the terminals is a lower bound for the forest ratio
multiplied by the weight of every dyadic occurrence in the forest. -/
theorem chr_weight (b : Bool) (D : Data n S) (C : chrClosed n S W) :
    (∏ r ∈ arn_terminals W, chrFactor b r) ≤
      chrL b ^ (∑ r ∈ W, branchCost r) * arnRatio W := by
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
  have boost : (∏ r ∈ U, chrBoost b (f r)) ≤ ∏ q ∈ W, chrBoost b q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (chr_boost b (pr _ (cover h))))
      (fun _ h _ => chr_boost b (pr _ h))
  have pair : 1 ≤ (∏ r ∈ U, chrFactor b r)*(∏ q ∈ W, chrBoost b q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => (chr_factor_pos b (pr _ (inside h))).le)))
    rw [←prod_mul_distrib]
    apply one_le_prod
    intro r rm
    obtain ⟨qm, dv, least⟩ := spec r rm
    exact chr_step b D C (inside rm) qm dv least
  have split : (∏ r ∈ U, chrFactor b r)*(∏ r ∈ L, chrFactor b r) =
      ∏ r ∈ W, chrFactor b r := prod_sdiff leaves
  calc
    (∏ r ∈ L, chrFactor b r) ≤
        ((∏ r ∈ U, chrFactor b r)*(∏ q ∈ W, chrBoost b q))*(∏ r ∈ L, chrFactor b r) :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => (chr_factor_pos b (pr _ (leaves h))).le) pair
    _ = (∏ r ∈ W, chrFactor b r)*(∏ q ∈ W, chrBoost b q) := by rw [mul_right_comm, split]
    _ = ∏ r ∈ W, chrL b ^ branchCost r * ((r:ℚ)/(r+1)) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun _ rm => chr_cancel b (pr _ rm)
    _ = _ := by unfold arnRatio; rw [prod_mul_distrib, prod_pow_eq_pow_sum]

#print axioms chr_pos
#print axioms chr_y_pos
#print axioms chr_y_le
#print axioms chr_factor_pos
#print axioms chr_boost
#print axioms chr_step
#print axioms chr_cancel
#print axioms chr_weight

end FiveSeedForest
