import Ulmus53Residual

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {b : Bool} {X Y L H : Finset ℕ} {z y : ℕ}

/-- One unit of charge at z and no other residual charge on this support. -/
def ulmOne (L X : Finset ℕ) (z : ℕ) : Prop :=
  ∀ s ∈ crlLabels 53, ulmRest L X s = if s = z then 1 else 0

def ulmSplit (H L X : Finset ℕ) (z y : ℕ) : Prop :=
  ulmOne L X z ∧ ulmOne L (H \ X) y

theorem ulm_label (h : 0 < tulSpare b z) :
    z = 17 ∨ (z = 53 ∧ b = false) := by
  by_cases eq : z = 17
  · exact Or.inl eq
  by_cases rest : z = 53 ∧ b = false
  · exact Or.inr rest
  simp [tulSpare, eq, rest] at h

theorem ulm_pair (sub : X ⊆ H) (inside : Y ⊆ H \ X)
    (cap : ∀ s ∈ crlLabels 53, ulmRest L H s ≤ tulSpare b s)
    (zm : z ∈ crlLabels 53) (xp : 0 < ulmRest L X z)
    (ym : y ∈ crlLabels 53) (yp : 0 < ulmRest L Y y) :
    b = false ∧ ((z = 17 ∧ y = 53) ∨ (z = 53 ∧ y = 17)) := by
  have bound (s : ℕ) (sm : s ∈ crlLabels 53) :
      ulmRest L Y s + ulmRest L X s ≤ tulSpare b s := by
    have sum := ulm_add sub L s
    have mono := ulm_mono inside L s
    have top := cap s sm
    omega
  have first := bound z zm
  have second := bound y ym
  have ne : z ≠ y := by
    intro eq
    subst y
    have one : tulSpare b z ≤ 1 := by unfold tulSpare; split_ifs <;> decide
    omega
  rcases ulm_label (show 0 < tulSpare b z by omega) with h | ⟨h, hb⟩ <;>
    rcases ulm_label (show 0 < tulSpare b y by omega) with k | ⟨k, kb⟩ <;>
    first | exact (ne (h.trans k.symm)).elim | exact ⟨kb, Or.inl ⟨h, k⟩⟩ | exact ⟨hb, Or.inr ⟨h, k⟩⟩

/-- When each forest needs one of the two units, there is no
remaining support charge on the part outside their union. -/
theorem ulm_exact (sub : X ⊆ H) (inside : Y ⊆ H \ X)
    (cap : ∀ s ∈ crlLabels 53, ulmRest L H s ≤ tulSpare false s)
    (pair : (z = 17 ∧ y = 53) ∨ (z = 53 ∧ y = 17))
    (xp : 0 < ulmRest L X z) (yp : 0 < ulmRest L Y y) : ulmSplit H L X z y := by
  have vp := yp.trans_le (ulm_mono inside L y)
  have eq (s : ℕ) (sm : s ∈ crlLabels 53) :
      ulmRest L X s = (if s = z then 1 else 0) ∧
      ulmRest L (H \ X) s = (if s = y then 1 else 0) := by
    have sum := ulm_add sub L s
    have top := cap s sm
    by_cases h : s = z
    · subst s
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tulSpare] at top ⊢ <;> omega
    by_cases k : s = y
    · subst s
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tulSpare] at top ⊢ <;> omega
    rw [if_neg h, if_neg k]
    have small : tulSpare false s = 0 := by
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tulSpare, h, k]
    omega
  exact ⟨fun s sm => (eq s sm).1, fun s sm => (eq s sm).2⟩

theorem ulm_allocation (xs : X ⊆ H) (ys : Y ⊆ H) (dis : Disjoint X Y)
    (cap : ∀ s ∈ crlLabels 53, ulmRest L H s ≤ tulSpare b s)
    (xp : ∃ z ∈ crlLabels 53, 0 < ulmRest L X z)
    (yp : ∃ y ∈ crlLabels 53, 0 < ulmRest L Y y) :
    b = false ∧ ((ulmSplit H L X 17 53 ∧ ulmSplit H L Y 53 17) ∨
      (ulmSplit H L X 53 17 ∧ ulmSplit H L Y 17 53)) := by
  obtain ⟨z, zm, zp⟩ := xp
  obtain ⟨y, ym, yp⟩ := yp
  have ysub : Y ⊆ H \ X := fun _ m =>
    mem_sdiff.mpr ⟨ys m, fun h => disjoint_left.mp dis h m⟩
  have xsub : X ⊆ H \ Y := fun _ m =>
    mem_sdiff.mpr ⟨xs m, fun h => disjoint_left.mp dis m h⟩
  obtain ⟨rfl, pair⟩ := ulm_pair xs ysub cap zm zp ym yp
  have left := ulm_exact xs ysub cap pair zp yp
  have right := ulm_exact ys xsub cap
    (show (y = 17 ∧ z = 53) ∨ (y = 53 ∧ z = 17) by tauto) yp zp
  refine ⟨rfl, ?_⟩
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨left, right⟩
  exact Or.inr ⟨left, right⟩

#print axioms ulm_label
#print axioms ulm_pair
#print axioms ulm_exact
#print axioms ulm_allocation

end FiveSeedForest
