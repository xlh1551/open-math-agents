import DroseraEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r i : ℕ} {S W : Finset ℕ}

def drsY (i q : ℕ) : ℚ := ((q:ℚ)-drsC i q)/(q+1)
def drsBoost (i q : ℕ) : ℚ := (q:ℚ)/(q-drsC i q)

theorem drs_pos (check : drsCheck i) (h : 1 < q) : 0 < (q:ℚ)-drsC i q :=
  sub_pos.mpr ((drs_unit check q).2.trans_lt (by exact_mod_cast h))

theorem drs_y_pos (check : drsCheck i) (h : 1 < q) : 0 < drsY i q :=
  div_pos (drs_pos check h) (by positivity)

theorem drs_y_le (check : drsCheck i) (q : ℕ) : drsY i q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(drs_unit check q).1])

theorem drs_y_dom (check : drsCheck i) (q : ℕ) : ctiY false q ≤ drsY i q :=
  div_le_div_of_nonneg_right (sub_le_sub_left (drs_dom check q) _) (by positivity)

theorem drs_boost (check : drsCheck i) (h : 1 < q) : 1 ≤ drsBoost i q :=
  (one_le_div (drs_pos check h)).mpr (sub_le_self _ (drs_unit check q).1)

theorem drs_step (check : drsCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S W) (rm : r ∈ W) (qm : q ∈ W) (dv : q ∣ r+1)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) (avoid : ∀ s ∈ drsMask i, ¬s ∣ r+1) :
    1 ≤ drsY i r * drsBoost i q := by
  obtain ⟨k, eq⟩ := dv
  have edge := mul_le_mul_of_nonneg_left (drs_edge check D shape C rm qm eq least avoid)
    (by positivity : (0:ℚ) ≤ q)
  have cast : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have pos := drs_pos check (ced_spec D (C.1 qm)).1.one_lt
  unfold drsY drsBoost
  rw [div_mul_div_comm, one_le_div (mul_pos (by positivity) pos)]
  rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [cast]]
  linarith only [edge]

theorem drs_cancel (check : drsCheck i) (h : 1 < q) :
    drsY i q * drsBoost i q = (q:ℚ)/(q+1) := by
  unfold drsY drsBoost
  rw [div_mul_div_comm, mul_comm ((q:ℚ)-drsC i q), mul_div_mul_right _ _ (drs_pos check h).ne']

theorem drs_weight (check : drsCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S W) (avoid : ∀ r ∈ W \ arn_terminals W, ∀ s ∈ drsMask i, ¬s ∣ r+1) :
    (∏ r ∈ arn_terminals W, drsY i r) ≤ arnRatio W := by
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
  have boost : (∏ r ∈ U, drsBoost i (f r)) ≤ ∏ q ∈ W, drsBoost i q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (drs_boost check (pr _ (cover h))))
      (fun _ h _ => drs_boost check (pr _ h))
  have pair : 1 ≤ (∏ r ∈ U, drsY i r)*(∏ q ∈ W, drsBoost i q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => (drs_y_pos check (pr _ (inside h))).le)))
    rw [←prod_mul_distrib]
    apply one_le_prod
    intro r rm
    obtain ⟨qm, dv, least⟩ := spec r rm
    exact drs_step check D shape C (inside rm) qm dv least (avoid r rm)
  have split : (∏ r ∈ U, drsY i r)*(∏ r ∈ L, drsY i r) =
      ∏ r ∈ W, drsY i r := prod_sdiff leaves
  calc
    (∏ r ∈ L, drsY i r) ≤
        ((∏ r ∈ U, drsY i r)*(∏ q ∈ W, drsBoost i q))*(∏ r ∈ L, drsY i r) :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => (drs_y_pos check (pr _ (leaves h))).le) pair
    _ = (∏ r ∈ W, drsY i r)*(∏ q ∈ W, drsBoost i q) := by rw [mul_right_comm, split]
    _ = arnRatio W := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun _ rm => drs_cancel check (pr _ rm)

#print axioms drs_pos
#print axioms drs_y_pos
#print axioms drs_y_le
#print axioms drs_y_dom
#print axioms drs_boost
#print axioms drs_step
#print axioms drs_cancel
#print axioms drs_weight

end FiveSeedForest
