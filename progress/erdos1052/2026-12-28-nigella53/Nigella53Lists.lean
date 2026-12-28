import Nemesia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def nglMasks (p : ℕ) (M : List (List ℕ)) := M.filter fun A => !(A.contains p)

def nglFree (p : ℕ) (C J : List ℕ) := p :: J.filter fun q => !(C.contains q)

def nglStop (e c p : ℕ) (C J : List ℕ) (M : List (List ℕ)) : Bool :=
  e.blt c || Bool.not (C.all fun q => J.contains q) || (nglMasks p M).isEmpty

variable {e c p : ℕ} {A C J : List ℕ} {M : List (List ℕ)}

theorem ngl_masks (pick : A ∈ M) (miss : p ∉ A) : A ∈ nglMasks p M := by
  exact List.mem_filter.mpr ⟨pick, by simpa [List.contains_iff_mem] using miss⟩

theorem ngl_free (p : ℕ) (C J : List ℕ) :
    (nglFree p C J).toFinset = insert p (J.toFinset \ C.toFinset) := by
  ext q
  simp [nglFree]

theorem ngl_stop (le : c ≤ e) (keep : A ∈ nglMasks p M)
    (kids : ∀ q ∈ C, q ∈ J.toFinset) : nglStop e c p C J M = false := by
  have all : (C.all fun q => J.contains q) = true :=
    List.all_eq_true.mpr fun q qm => List.contains_iff_mem.mpr (List.mem_toFinset.mp (kids q qm))
  have live : (nglMasks p M).isEmpty = false := by
    cases eq : nglMasks p M with
    | nil => rw [eq] at keep; exact (List.not_mem_nil keep).elim
    | cons => rfl
  simp only [nglStop, ger_blt le, all, live, Bool.not_true, Bool.false_or]

#print axioms ngl_masks
#print axioms ngl_free
#print axioms ngl_stop

end FiveSeedForest
