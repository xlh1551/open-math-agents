import DryasEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r i : ℕ} {S W : Finset ℕ}

def dryY (i q : ℕ) : ℚ := ((q:ℚ)-dryC i q)/(q+1)
def dryBoost (i q : ℕ) : ℚ := (q:ℚ)/(q-dryC i q)

theorem dry_pos (check : dryCheck i) (h : 1 < q) : 0 < (q:ℚ)-dryC i q :=
  sub_pos.mpr ((dry_unit check q).2.trans_lt (by exact_mod_cast h))

theorem dry_y_pos (check : dryCheck i) (h : 1 < q) : 0 < dryY i q :=
  div_pos (dry_pos check h) (by positivity)

theorem dry_y_le (check : dryCheck i) (q : ℕ) : dryY i q ≤ 1 :=
  (div_le_one (by positivity : (0:ℚ) < q+1)).mpr (by linarith [(dry_unit check q).1])

theorem dry_y_dom (check : dryCheck i) (q : ℕ) : ctiY false q ≤ dryY i q :=
  div_le_div_of_nonneg_right (sub_le_sub_left (dry_dom check q) _) (by positivity)

theorem dry_boost (check : dryCheck i) (h : 1 < q) : 1 ≤ dryBoost i q :=
  (one_le_div (dry_pos check h)).mpr (sub_le_self _ (dry_unit check q).1)

theorem dry_step (check : dryCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S W) (rm : r ∈ W) (qm : q ∈ W) (dv : q ∣ r+1)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) (avoid : ∀ s ∈ dryMask i, ¬s ∣ r+1) :
    1 ≤ dryY i r * dryBoost i q := by
  obtain ⟨k, eq⟩ := dv
  have edge := mul_le_mul_of_nonneg_left (dry_edge check D shape C rm qm eq least avoid)
    (by positivity : (0:ℚ) ≤ q)
  have cast : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have pos := dry_pos check (ced_spec D (C.1 qm)).1.one_lt
  unfold dryY dryBoost
  rw [div_mul_div_comm, one_le_div (mul_pos (by positivity) pos)]
  rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [cast]]
  linarith only [edge]

theorem dry_cancel (check : dryCheck i) (h : 1 < q) :
    dryY i q * dryBoost i q = (q:ℚ)/(q+1) := by
  unfold dryY dryBoost
  rw [div_mul_div_comm, mul_comm ((q:ℚ)-dryC i q), mul_div_mul_right _ _ (dry_pos check h).ne']

theorem dry_weight (check : dryCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S W) (avoid : ∀ r ∈ W \ arn_terminals W, ∀ s ∈ dryMask i, ¬s ∣ r+1) :
    (∏ r ∈ arn_terminals W, dryY i r) ≤ arnRatio W := by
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
  have boost : (∏ r ∈ U, dryBoost i (f r)) ≤ ∏ q ∈ W, dryBoost i q := by
    rw [←prod_image inj]
    exact prod_le_prod_of_subset_of_one_le cover
      (fun _ h => zero_le_one.trans (dry_boost check (pr _ (cover h))))
      (fun _ h _ => dry_boost check (pr _ h))
  have pair : 1 ≤ (∏ r ∈ U, dryY i r)*(∏ q ∈ W, dryBoost i q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left boost
      (prod_nonneg (fun _ h => (dry_y_pos check (pr _ (inside h))).le)))
    rw [←prod_mul_distrib]
    apply one_le_prod
    intro r rm
    obtain ⟨qm, dv, least⟩ := spec r rm
    exact dry_step check D shape C (inside rm) qm dv least (avoid r rm)
  have split : (∏ r ∈ U, dryY i r)*(∏ r ∈ L, dryY i r) =
      ∏ r ∈ W, dryY i r := prod_sdiff leaves
  calc
    (∏ r ∈ L, dryY i r) ≤
        ((∏ r ∈ U, dryY i r)*(∏ q ∈ W, dryBoost i q))*(∏ r ∈ L, dryY i r) :=
      le_mul_of_one_le_left (prod_nonneg fun _ h => (dry_y_pos check (pr _ (leaves h))).le) pair
    _ = (∏ r ∈ W, dryY i r)*(∏ q ∈ W, dryBoost i q) := by rw [mul_right_comm, split]
    _ = arnRatio W := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl fun _ rm => dry_cancel check (pr _ rm)

#print axioms dry_pos
#print axioms dry_y_pos
#print axioms dry_y_le
#print axioms dry_y_dom
#print axioms dry_boost
#print axioms dry_step
#print axioms dry_cancel
#print axioms dry_weight

end FiveSeedForest
