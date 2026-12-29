import Tussilago53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S X Y L H : Finset ℕ}

/-- The part of the charge that is not on a selected key. -/
def ulmRest (L X : Finset ℕ) (s : ℕ) : ℕ := charge (X \ L) s

theorem ulm_rest (L X : Finset ℕ) (s : ℕ) :
    ulmRest L X s + charge (X ∩ L) s = charge X s := by
  have id : X \ (X ∩ L) = X \ L := by
    ext q
    simp only [mem_sdiff, mem_inter]
    tauto
  have h := tus_charge (show X ∩ L ⊆ X from inter_subset_left) s
  rw [id] at h
  exact h

theorem ulm_mono (sub : X ⊆ H) (L : Finset ℕ) (s : ℕ) :
    ulmRest L X s ≤ ulmRest L H s := by
  have small : X \ L ⊆ H \ L := by
    intro q qm
    obtain ⟨xm, miss⟩ := mem_sdiff.mp qm
    exact mem_sdiff.mpr ⟨sub xm, miss⟩
  unfold ulmRest
  exact (Nat.le_add_left _ _).trans_eq (tus_charge small s)

theorem ulm_add (sub : X ⊆ H) (L : Finset ℕ) (s : ℕ) :
    ulmRest L (H \ X) s + ulmRest L X s = ulmRest L H s := by
  have small : X \ L ⊆ H \ L := by
    intro q qm
    obtain ⟨xm, miss⟩ := mem_sdiff.mp qm
    exact mem_sdiff.mpr ⟨sub xm, miss⟩
  have id : (H \ L) \ (X \ L) = (H \ X) \ L := by
    ext q
    simp only [mem_sdiff]
    tauto
  have h := tus_charge small s
  rw [id] at h
  exact h

/-- Pointwise budget from the two possible selections at index sixty.
The full source contains the anchor forest, so only an upper bound is needed. -/
theorem ulm_cap (b : Bool)
    (vector : chvVector (sourceForest n S 2) 53 = tmxH50.1)
    (sel : lotChosen n S = tulKeys b) (s : ℕ) (sm : s ∈ crlLabels 53) :
    ulmRest (lotChosen n S) (anchorForest n S) s ≤ tulSpare b s := by
  let H := anchorForest n S
  let T := sourceForest n S 2
  have sub : H ⊆ T := fun _ h => mem_of_mem_erase h
  have cut := tus_charge sub s
  have sum : ulmRest (lotChosen n S) H s + charge (lotChosen n S) s = charge H s :=
    tus_charge (lot_inside n S) s
  have pr : ∀ p ∈ crlLabels 53, p.Prime := by decide
  have pos : 0 < ∏ q ∈ tulKeys b, (q+1) := prod_pos (fun _ _ => Nat.succ_pos _)
  have low : fmtGet tmxH50.1 s - tulSpare b s ≤ charge (tulKeys b) s :=
    ((pr s sm).pow_dvd_iff_le_factorization pos.ne').mp ((tul_spent b).2 s sm)
  rw [←sel, ←vector, fmt_get _ sm] at low
  change charge T s - tulSpare b s ≤ charge (lotChosen n S) s at low
  change ulmRest (lotChosen n S) H s ≤ _
  omega

theorem ulm_spare {t : ℕ} (D : Data n S) (shape : S = crlLabels 53)
    (tp : t.Prime) (td : t ∣ padicValNat 2 n) (big : 13 ≤ t) :
    ∃ z ∈ crlLabels 53, 0 < ulmRest (lotChosen n S) (arnForest n S t) z := by
  obtain ⟨z, zm, _, extra⟩ := tus_spare D tp td big
  have sum := ulm_rest (lotChosen n S) (arnForest n S t) z
  refine ⟨z, shape ▸ zm, ?_⟩
  omega

#print axioms ulm_rest
#print axioms ulm_mono
#print axioms ulm_add
#print axioms ulm_cap
#print axioms ulm_spare

end FiveSeedForest
