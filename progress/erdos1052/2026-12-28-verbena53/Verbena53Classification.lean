import Verbena53Sound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vrb_first :
    vrbScan false {17} (vrbRows false) 120000 2353 ∅ = true := by
  exact vrb_join vac31 _ (vrb_join vac37 vacRows vrb_block0 vrb_block1)
    (vrb_join vac37 vacRows vrb_block2 vrb_block3)

theorem vrb_second :
    vrbScan false {53} (vrbRows false) 159000000 1000003 ∅ = true := by
  exact vrb_join vac31 _ (vrb_join vac37 vacRows vrb_block4 vrb_block5)
    (vrb_join vac37 vacRows vrb_block6 vrb_block7)

theorem vrb_both :
    vrbScan false {17,53} (vrbRows false) 6360000000000 2353007059 ∅ = true := by
  exact vrb_join vac31 _ (vrb_join vac37 vacRows vrb_block8 vrb_block9)
    (vrb_join vac37 vacRows vrb_block10 vrb_block11)

theorem vrb_extra :
    vrbScan true {17} (vrbRows true) 120000 2353 ∅ = true := by
  exact vrb_join vrb13567 _
    (vrb_join vac31 _ (vrb_join vac37 vacRows vrb_block12 vrb_block13)
      (vrb_join vac37 vacRows vrb_block14 vrb_block15))
    (vrb_join vac31 _ (vrb_join vac37 vacRows vrb_block16 vrb_block17)
      (vrb_join vac37 vacRows vrb_block18 vrb_block19))

theorem vrb_budget (b : Bool) :
    ∀ Z ∈ (valBudget b).powerset, Z.Nonempty →
      Z = {17} ∨ (b = false ∧ (Z = {53} ∨ Z = {17,53})) := by
  cases b <;> decide +kernel

theorem vrb_member {b : Bool} {x : ValState} (ready : valReady b x) :
    x ∈ vrbAllowed b := by
  obtain ⟨Z, X⟩ := x
  obtain ⟨nz, budget, sub, near⟩ := ready
  have rows := vrb_rows b
  have cut : X ⊆ ((vrbRows b).map Prod.fst).toFinset := sub.trans rows.1
  have sound : ∀ a d : ℕ, 0 < d → valBase Z = (a:ℚ)/d →
      vrbScan b Z (vrbRows b) a d ∅ = true → (Z,X) ∈ vrbAllowed b := by
    intro a d dp coef test
    change valNear b (valBase Z * ∏ q ∈ X, vacCoeff q) at near
    rw [coef] at near
    have hit := vrb_scan _ rows.2 dp cut test near
    rwa [union_empty] at hit
  rcases vrb_budget b Z (mem_powerset.mpr budget) nz with rfl | ⟨rfl, rfl | rfl⟩
  · apply sound 120000 2353 (by decide) (by push_cast; exact vrb_base.1)
    cases b
    · exact vrb_first
    exact vrb_extra
  · exact sound 159000000 1000003 (by decide) (by push_cast; exact vrb_base.2.1) vrb_second
  exact sound 6360000000000 2353007059 (by decide) (by push_cast; exact vrb_base.2.2) vrb_both

def vrbHeight (b : Bool) : ℕ := if b then 3 else 2

def vrbRank (b : Bool) (x : ValState) : ℕ :=
  if 14 ≤ x.2.card then vrbHeight b else if b ∧ 5 < x.2.card then 2 else 1

theorem vrb_rank (b : Bool) : ∀ x ∈ vrbAllowed b,
    0 < vrbRank b x ∧ vrbRank b x ≤ vrbHeight b ∧
    ∀ y ∈ vrbAllowed b, x < y → vrbRank b x < vrbRank b y := by
  have scan : ∀ x ∈ vrbAllowed b, 0 < vrbRank b x ∧ vrbRank b x ≤ vrbHeight b ∧
      ∀ y ∈ vrbAllowed b, x.1 ⊆ y.1 → x.2 ⊆ y.2 → x ≠ y →
        vrbRank b x < vrbRank b y := by
    cases b <;> decide +kernel
  intro x xm
  obtain ⟨lo, hi, step⟩ := scan x xm
  exact ⟨lo, hi, fun y ym h => step y ym h.le.1 h.le.2 h.ne⟩

#print axioms vrb_first
#print axioms vrb_second
#print axioms vrb_both
#print axioms vrb_extra
#print axioms vrb_budget
#print axioms vrb_member
#print axioms vrb_rank

end FiveSeedForest
