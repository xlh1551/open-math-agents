import DryasTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r k i : ℕ} {S W : Finset ℕ}

def dryC (i q : ℕ) : ℚ := (dryScale i q : ℚ)/1000000

theorem dry_scale (check : dryCheck i) (q : ℕ) : dryScale i q ≤ ctiScale false q := by
  by_cases hit : q ∈ dryKeys i
  · exact (check.2 q hit).2.1
  rw [dryScale, if_neg hit]

theorem dry_dom (check : dryCheck i) (q : ℕ) : dryC i q ≤ ctiC false q :=
  div_le_div_of_nonneg_right (by exact_mod_cast dry_scale check q) (by norm_num)

theorem dry_unit (check : dryCheck i) (q : ℕ) : 0 ≤ dryC i q ∧ dryC i q ≤ 1 :=
  ⟨by unfold dryC; positivity, (dry_dom check q).trans (cti_unit false q).2⟩

theorem dry_patch (check : dryCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S W) (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) (avoid : ∀ s ∈ dryMask i, ¬s ∣ r+1)
    (key : q ∈ dryKeys i) : 1000000 + dryScale i r ≤ k * dryScale i q := by
  have lim := (dry_scale check r).trans (cti_bounds false r)
  obtain ⟨floor, _, row⟩ := check.2 q key
  by_cases big : 1600 ≤ k
  · have mul := Nat.mul_le_mul big floor
    omega
  obtain ⟨rem, no, _⟩ := chr_multiplier D C rm qm eq least
  have small := dry_small k (List.mem_range.mpr (lt_of_not_ge big)) rem no
  have same : q*k-1 = r := by omega
  rcases row k small with worst|charge|child|composite|good
  · omega
  · obtain ⟨s, sm, dv⟩ := charge
    exact (avoid s sm (by rw [eq]; exact dvd_mul_of_dvd_right dv _)).elim
  · obtain ⟨p, pm, dv, bad⟩ := child
    obtain ⟨pr, ne, out⟩ := dry_outside p pm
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
theorem dry_edge (check : dryCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (C : chrClosed n S W) (rm : r ∈ W) (qm : q ∈ W) (eq : r+1 = q*k)
    (least : ∀ p ∈ W, p ∣ r+1 → q ≤ p) (avoid : ∀ s ∈ dryMask i, ¬s ∣ r+1) :
    1 + dryC i r ≤ (k:ℚ) * dryC i q := by
  by_cases hit : q ∈ dryKeys i
  · have cast : (1000000:ℚ) + dryScale i r ≤ (k:ℚ) * dryScale i q := by
      exact_mod_cast dry_patch check D shape C rm qm eq least avoid hit
    unfold dryC
    linarith only [cast]
  have same : dryC i q = ctiC false q := by rw [dryC, dryScale, if_neg hit, ctiC]
  have old := cti_edge false D C rm qm eq least
  have one : ctiL false = 1 := by norm_num [ctiL, ctiNum]
  rw [one, one_pow, one_mul, sub_self, mul_zero, add_zero] at old
  rw [same]
  linarith only [old, dry_dom check r]

#print axioms dry_scale
#print axioms dry_dom
#print axioms dry_unit
#print axioms dry_patch
#print axioms dry_edge

end FiveSeedForest
