import DryasWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n i : ℕ} {S L : Finset ℕ} {b : Bool}

def dryFree (b : Bool) : Finset ℕ :=
  if b then {7,127,8191} else {7,31,127,8191}

def dryFloor (b : Bool) (i : ℕ) : ℚ :=
  (∏ q ∈ dryFree b, dryY i q) * (49151/49152)

theorem dry_free_pos (b : Bool) (check : dryCheck i) (q : ℕ) (qm : q ∈ dryFree b) :
    0 ≤ dryY i q := by
  have cert : ∀ p ∈ dryFree b, 1 < p := by cases b <;> decide
  exact (dry_y_pos check (cert q qm)).le

theorem dry_floor_pos (b : Bool) (check : dryCheck i) : 0 ≤ dryFloor b i :=
  mul_nonneg (prod_nonneg (dry_free_pos b check)) (by norm_num)

theorem dry_free (check : dryCheck i) (D : Data n S) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (closed : chrClosed n S (csmW n S b L)) :
    dryFloor b i ≤ ∏ q ∈ cedFree n S, dryY i q := by
  let Z := cedFree n S ∩ dryFree b
  let R := cedFree n S \ Z
  have sub : Z ⊆ cedFree n S := inter_subset_left
  have short : (∏ q ∈ dryFree b, dryY i q) ≤ ∏ q ∈ Z, dryY i q :=
    prod_le_prod_of_subset_of_le_one inter_subset_right (dry_free_pos b check)
      (fun q _ _ => dry_y_le check q)
  have incl : R ⊆ ctoLeaves n S b L :=
    fun _ h => mem_union.mpr (Or.inl (mem_sdiff.mp h).1)
  have absent (q : ℕ) (qm : q ∈ dryFree b) : q ∉ R := by
    intro h
    exact (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1, qm⟩)
  have no : 31 ∉ R := by
    by_cases on : b = true
    · exact fun h => cto_miss D hb on L (incl h)
    exact absent 31 (by rw [dryFree, if_neg on]; decide)
  have late : (49151:ℚ)/49152 ≤ ∏ q ∈ R, dryY i q := by
    apply le_trans (cyp_free_tail D closed incl (absent 7 (by cases b <;> decide)) no
      (absent 127 (by cases b <;> decide)) (absent 8191 (by cases b <;> decide)))
    exact prod_le_prod (fun _ h => (cti_y_pos false (cyp_form D closed (incl h)).1.one_lt).le)
      (fun q _ => dry_y_dom check q)
  apply le_trans (mul_le_mul short late (by norm_num) ((prod_nonneg (dry_free_pos b check)).trans short))
  rw [mul_comm, prod_sdiff sub]

theorem dry_paid (check : dryCheck i) (D : Data n S) (shape : S = crlLabels 53) :
    let T := sourceForest n S 2
    let V := cedPaid n S ∩ ctoFiftyThree.toFinset
    let g := dpsResidual (chvVector T 53) V
    (∏ q ∈ V, dryY i q) * dpsTail g ≤ ∏ q ∈ cedPaid n S, dryY i q := by
  intro T V g
  have sub : V ⊆ cedPaid n S := inter_subset_left
  have tail : dpsTail g ≤ ∏ q ∈ cedPaid n S \ V, dryY i q := by
    apply le_trans (dps_tail D shape)
    exact prod_le_prod (fun _ h => (cti_y_pos false (cis_left D (mem_sdiff.mp h).1).1.one_lt).le)
      (fun q _ => dry_y_dom check q)
  apply le_trans (mul_le_mul_of_nonneg_left tail
    (prod_nonneg fun _ h => (dry_y_pos check (cis_left D (sub h)).1.one_lt).le))
  rw [mul_comm, prod_sdiff sub]

theorem dry_avoid (check : dryCheck i) (D : Data n S) (shape : S = crlLabels 53)
    (empty : ∀ s ∈ dryMask i, dpsResidual (chvVector (sourceForest n S 2) 53)
      (cedPaid n S ∩ ctoFiftyThree.toFinset) s = 0) :
    let W := anchorForest n S
    ∀ r ∈ W \ arn_terminals W, ∀ s ∈ dryMask i, ¬s ∣ r+1 := by
  intro W r rm s sm dv
  let V := cedPaid n S ∩ ctoFiftyThree.toFinset
  have hs : s ∈ S := by rw [shape]; exact check.1 sm
  have sub : V ⊆ sourceForest n S 2 := inter_subset_left.trans (dpl_sub n S)
  have miss : r ∉ V := fun h => (mem_sdiff.mp rm).2 (mem_filter.mp (mem_inter.mp h).1).1
  have le := dpl_out sub (mem_of_mem_erase (mem_sdiff.mp rm).1) miss s
  have zero := empty s sm
  rw [dps_residual D shape (show V ⊆ ctoFiftyThree.toFinset from inter_subset_right) s hs] at zero
  have pos := ((D.repeated s).mp hs).1.factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
  change charge (sourceForest n S 2) s - charge V s = 0 at zero
  exact (Nat.not_lt_of_ge (le.trans (le_of_eq zero))) pos

abbrev dryTests (b : Bool) (v : ChvVector) (V : Finset ℕ) : Prop :=
  let M := chvProduct 53 v
  let m := Nat.log2 M + 1
  let g := dpsResidual v V
  ∀ i ∈ [0,1], (∀ s ∈ dryMask i, g s = 0) →
    dryFloor b i * ((∏ q ∈ V, dryY i q) * dpsTail g) ≤ csmRatio m M * (1+1/2^30)

theorem dry_tests (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    dryTests b (chvVector (sourceForest n S 2) 53) (cedPaid n S ∩ ctoFiftyThree.toFinset) := by
  unfold dryTests
  intro M m g i im empty
  let T := sourceForest n S 2
  have check := dry_check i im
  have shape := (cyt_cases D large cost hb).1
  obtain ⟨L, roots, _⟩ := dia_table D large cost hb
  have closed := cyp_closed D hb roots.1
  have weight := dry_weight check D shape (chr_anchor n S) (dry_avoid check D shape empty)
  have ht : (53:ℕ) = 41 ∨ 53 = 53 := Or.inr rfl
  have size : oddCost (crlLabels 53) T = oddCost S T := by rw [←shape]
  have prod : M = aubOdd (crlLabels 53) T := (cfv_expand ht T size).2.1
  rw [←shape] at prod
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  unfold m
  rw [prod, ←index]
  apply le_trans _ (weight.trans (cypd_binary D large).2)
  rw [mul_comm]
  apply le_trans (mul_le_mul (dry_paid check D shape) (dry_free check D hb closed)
    (dry_floor_pos b check)
    (prod_nonneg fun _ h => (dry_y_pos check (cis_left D h).1.one_lt).le))
  unfold cedPaid cedFree
  rw [prod_filter_mul_prod_filter_not]

#print axioms dry_free_pos
#print axioms dry_floor_pos
#print axioms dry_free
#print axioms dry_paid
#print axioms dry_avoid
#print axioms dry_tests

end FiveSeedForest
