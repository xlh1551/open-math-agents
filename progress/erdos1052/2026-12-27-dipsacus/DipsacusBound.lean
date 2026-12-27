import DipsacusSieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S V : Finset ℕ}

def dpsValue (p : ℕ) : ℚ := ((p:ℚ)-1)/(p+1)

def dpsTail (g : ℕ → ℕ) : ℚ :=
  (∏ q ∈ dpsFit g, dpsValue q) * (262143/262145)^(∑ s ∈ crlLabels 53, g s)

def dpsResidual (v : ChvVector) (V : Finset ℕ) (s : ℕ) : ℕ :=
  crwH 53 v s - cypDebit false V s

theorem dps_residual (D : Data n S) (shape : S = crlLabels 53)
    (sub : V ⊆ ctoFiftyThree.toFinset) :
    let T := sourceForest n S 2
    ∀ s ∈ S, dpsResidual (chvVector T 53) V s = charge T s - charge V s := by
  intro T s sm
  have correct := crw_equal (t := 53) (Or.inr rfl) T
  rw [←shape] at correct
  rw [dpsResidual, correct s sm, dml_exact D shape sub sm]

theorem dps_loss (q : ℕ) : dpsValue q ≤ ctiY false q := by
  unfold dpsValue ctiY
  exact div_le_div_of_nonneg_right (sub_le_sub_left (cti_unit false q).2 _) (by positivity)

theorem dps_late (gt : 262144 < q+1) : 262143/262145 ≤ ctiY false q := by
  have le : (262145:ℚ) ≤ q+1 := by exact_mod_cast (show 262145 ≤ q+1 from gt)
  apply le_trans _ (cti_loss false q)
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<262145) le]

/-- Include every affordable middle candidate, even one absent from the
binary forest. The exponent for the late tail still includes their cost. -/
theorem dps_tail (D : Data n S) (shape : S = crlLabels 53) :
    let T := sourceForest n S 2
    let V := cedPaid n S ∩ ctoFiftyThree.toFinset
    let g := dpsResidual (chvVector T 53) V
    dpsTail g ≤ ∏ q ∈ cedPaid n S \ V, ctiY false q := by
  intro T V g
  let R := cedPaid n S \ V
  let A := R.filter fun q => q+1 ≤ 262144
  let B := R.filter fun q => ¬q+1 ≤ 262144
  have correct : ∀ s ∈ S, g s = charge T s - charge V s :=
    dps_residual D shape inter_subset_right
  have sub : A ⊆ dpsFit g := by
    intro q qm
    obtain ⟨m, hi⟩ := mem_filter.mp qm
    obtain ⟨hit, fit⟩ := mem_filter.mp (dps_fit D shape m hi)
    refine mem_filter.mpr ⟨hit, ?_⟩
    intro s sm
    rw [correct s (by rwa [shape])]
    exact fit s sm
  have bounds (q : ℕ) (h : q ∈ dpsFit g) : 0 ≤ dpsValue q ∧ dpsValue q ≤ 1 := by
    have cert : ∀ p ∈ dpsCandidates, 0 ≤ dpsValue p ∧ dpsValue p ≤ 1 := by decide +kernel
    exact cert q (mem_filter.mp h).1
  have middle : (∏ q ∈ dpsFit g, dpsValue q) ≤ ∏ q ∈ A, ctiY false q := by
    apply le_trans (prod_le_prod_of_subset_of_le_one sub
      (fun q h => (bounds q h).1) (fun q h _ => (bounds q h).2))
    exact prod_le_prod (fun q h => (bounds q (sub h)).1) (fun q _ => dps_loss q)
  have card : B.card ≤ ∑ s ∈ crlLabels 53, g s := by
    rw [←shape, sum_congr rfl correct]
    exact (card_le_card (show B ⊆ R from filter_subset _ _)).trans
      (dpl_count D (show V ⊆ cedPaid n S from inter_subset_left))
  have late := cyp_uniform (by norm_num : (0:ℚ) ≤ 262143/262145) (by norm_num)
    card (fun _ h => dps_late (lt_of_not_ge (mem_filter.mp h).2))
  apply le_trans (mul_le_mul middle late (pow_nonneg (by norm_num) _)
    ((prod_nonneg fun q h => (bounds q h).1).trans middle))
  unfold A B
  rw [prod_filter_mul_prod_filter_not]

#print axioms dps_residual
#print axioms dps_loss
#print axioms dps_late
#print axioms dps_tail

end FiveSeedForest
