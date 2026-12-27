import DroseraTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r k i : ℕ} {S W : Finset ℕ}

def drsC (i q : ℕ) : ℚ := (drsScale i q : ℚ)/1000000

theorem drs_scale (check : drsCheck i) (q : ℕ) : drsScale i q ≤ ctiScale false q := by
  by_cases hit : q ∈ drsKeys i
  · exact (check.2 q hit).2.1
  rw [drsScale, if_neg hit]

theorem drs_dom (check : drsCheck i) (q : ℕ) : drsC i q ≤ ctiC false q :=
  div_le_div_of_nonneg_right (by exact_mod_cast drs_scale check q) (by norm_num)

theorem drs_unit (check : drsCheck i) (q : ℕ) : 0 ≤ drsC i q ∧ drsC i q ≤ 1 :=
  ⟨by unfold drsC; positivity, (drs_dom check q).trans (cti_unit false q).2⟩

theorem drs_patch (check : drsCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S W) (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) (avoid : ∀ s ∈ drsMask i, ¬s ∣ r+1)
    (key : q ∈ drsKeys i) : 1000000 + drsScale i r ≤ k * drsScale i q := by
  have lim := (drs_scale check r).trans (cti_bounds false r)
  obtain ⟨floor, _, row⟩ := check.2 q key
  by_cases big : 500 ≤ k
  · have mul := Nat.mul_le_mul big floor
    omega
  obtain ⟨rem, no, _⟩ := chr_multiplier D C rm qm eq least
  have small := drs_small k (List.mem_range.mpr (lt_of_not_ge big)) rem no
  have same : q*k-1 = r := by omega
  rcases row k small with worst|charge|child|composite|good
  · omega
  · obtain ⟨s, sm, dv⟩ := charge
    exact (avoid s sm (by rw [eq]; exact dvd_mul_of_dvd_right dv _)).elim
  · obtain ⟨p, pm, dv, bad⟩ := child
    obtain ⟨pr, ne, out⟩ := drs_outside p pm
    rw [←shape] at out
    have hit : p ∣ r+1 := by rw [eq]; exact dvd_mul_of_dvd_right dv _
    have strict := cnf_strict D C rm qm eq least pr ne out dv
    have res := (ced_spec D (C.1 (chr_child D C rm pr ne out hit))).2
    exact (bad.elim strict.not_ge (fun no => no res)).elim
  · rw [same] at composite
    obtain ⟨d, _, two, lt, hit⟩ := composite
    exact (Nat.not_prime_of_dvd_of_lt hit two lt (ced_spec D (C.1 rm)).1).elim
  rwa [same] at good

/-- The old edge inequality is sufficient at any unchanged child.
When the child is patched, the new inequality uses the forbidden labels
of the parent multiplier. -/
theorem drs_edge (check : drsCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S W) (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) (avoid : ∀ s ∈ drsMask i, ¬s ∣ r+1) :
    1 + drsC i r ≤ (k:ℚ) * drsC i q := by
  by_cases hit : q ∈ drsKeys i
  · have cast : (1000000:ℚ) + drsScale i r ≤ (k:ℚ) * drsScale i q := by
      exact_mod_cast drs_patch check D shape C rm qm eq least avoid hit
    unfold drsC
    linarith only [cast]
  have same : drsC i q = ctiC false q := by rw [drsC, drsScale, if_neg hit, ctiC]
  have old := cti_edge false D C rm qm eq least
  have one : ctiL false = 1 := by norm_num [ctiL, ctiNum]
  rw [one, one_pow, one_mul, sub_self, mul_zero, add_zero] at old
  rw [same]
  linarith only [old, drs_dom check r]

#print axioms drs_scale
#print axioms drs_dom
#print axioms drs_unit
#print axioms drs_patch
#print axioms drs_edge

end FiveSeedForest
