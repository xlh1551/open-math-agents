import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import OAI.Combinatorics.Progressions.Model

/-! Comparing the two progression-free predicates and both extremal numbers.
The forward direction is the merged no_positive_step proof of @NicholasWierenga
from the Erdős 142 reduction, itself credited there to reduction R2. The
reverse implication, equality of extrema and transfer are by @xlh1551. -/
namespace Erdos142ExtremalBridge
open OAI.Erdos3

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)


theorem free_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ APFree A k := by
  refine ⟨no_positive_step hk, ?_⟩
  intro h t ht hprog
  obtain ⟨a,d,hcard,hset⟩ := hprog
  exfalso
  apply h
  have hd : 0 < d := by
    by_contra! e
    have zero : d = 0 := by omega
    subst d
    have singleton : t = {a} := by
      rw [hset]
      ext n
      constructor
      · rintro ⟨i,hi,rfl⟩
        simp
      · intro hn
        refine ⟨0, by exact_mod_cast (show 0 < k by omega), ?_⟩
        simpa using hn.symm
    rw [singleton] at hcard
    have h1 : (1 : ℕ∞) = k := by simpa using hcard
    exact (ne_of_lt hk) (by exact_mod_cast h1)
  refine ⟨a,d,hd,fun i hi => ht ?_⟩
  rw [hset]
  exact ⟨i,by exact_mod_cast hi,by simp⟩

theorem card_le_extremal {k N : ℕ} {S : Finset ℕ}
    (included : S ⊆ Finset.Icc 1 N) (free : APFree (S : Set ℕ) k) :
    S.card ≤ extremalNumber k N := by
  classical
  exact Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr included,free⟩)

theorem maxCard_eq (k N : ℕ) (hk : 1 < k) :
    Set.IsAPOfLengthFree.maxCard k N = extremalNumber k N := by
  classical
  let C : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have bounded : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S,hs,_,rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  change sSup C = _
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨S,hs,hf,rfl⟩
    exact card_le_extremal hs ((free_iff hk).mp hf)
  · apply Finset.sup_le
    intro S hS
    obtain ⟨hs,hf⟩ := Finset.mem_filter.mp hS
    exact le_csSup bounded ⟨S,Finset.mem_powerset.mp hs,(free_iff hk).mpr hf,rfl⟩

/-- The exact finite-set hypothesis in the coloring reduction #36820 follows
by specialization of the published quantitative density theorem. -/
theorem density_transfer (quant : QuantitativeDensityTheorem) :
    ∀ k : ℕ, 4 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
      ∀ (N : ℕ) (S : Finset ℕ), 3 ≤ N → S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        (S.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) := by
  intro k hk
  obtain ⟨C,c,η,hC,hc,hη,hN⟩ := quant k (by omega)
  refine ⟨C,c,η,hC,hc,hη,?_⟩
  intro N S hn hs hf
  exact (Nat.cast_le.mpr (card_le_extremal hs hf)).trans (hN N hn)

end Erdos142ExtremalBridge
#print axioms Erdos142ExtremalBridge.free_iff
#print axioms Erdos142ExtremalBridge.maxCard_eq
#print axioms Erdos142ExtremalBridge.density_transfer
