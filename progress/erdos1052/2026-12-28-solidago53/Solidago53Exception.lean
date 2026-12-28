import Solidago53Three

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

theorem sldx_extra : ∀ p ∈ lotKeys, p ∉ insert 7 sldxLimit →
    ∃ s ∈ crlLabels 53, s^(fmtGet sldxExcept s + 1) ∣ ∏ q ∈ insert p sldxKeys, (q+1) := by
  decide +kernel

theorem sldx_subset (D : Data n S) (shape : S = crlLabels 53)
    (vector : chvVector (sourceForest n S 2) 53 = sldxExcept)
    (keys : sldxKeys ⊆ lotChosen n S) : lotChosen n S ⊆ insert 7 sldxLimit := by
  intro p pm
  by_contra absent
  obtain ⟨s, sm, dv⟩ := sldx_extra p (mem_inter.mp pm).2 absent
  have prime := ((D.repeated s).mp (by rwa [shape])).1
  have extra : insert p sldxKeys ⊆ lotChosen n S := insert_subset pm keys
  have inc : insert p sldxKeys ⊆ sourceForest n S 2 :=
    fun _ m => mem_of_mem_erase (lot_inside n S (extra m))
  have pos : 0 < ∏ q ∈ sourceForest n S 2, (q+1) :=
    prod_pos (fun q _ => Nat.succ_pos q)
  have bad : fmtGet sldxExcept s + 1 ≤ charge (sourceForest n S 2) s :=
    (prime.pow_dvd_iff_le_factorization pos.ne').mp
      (dv.trans (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) inc))
  rw [←vector, fmt_get _ sm] at bad
  exact (Nat.lt_irrefl _ bad)

theorem sldx_price :
    ¬ lrwRate^16 * (hthTail 11 23 * cinPair false *
      (csmRatio (fmtBits sldxExcept) (chvProduct 53 sldxExcept) *
        ∏ q ∈ lrwSet false \ insert 7 sldxKeys, lrwW q)) ≤
        lrwRate^(fmtBits sldxExcept) * csmU false := by
  decide +kernel

/-- Adding 7 is impossible. Both optional keys give the same outside price. -/
theorem sldx_exception (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (vector : chvVector (sourceForest n S 2) 53 = sldxExcept) :
    let F := lotChosen n S
    kdnM n S = 62 ∧ 7 ∉ F ∧ sldxKeys ⊆ F ∧ F ⊆ sldxLimit ∧
      (8191 ∈ F ∨ 10111 ∈ F) := by
  intro F
  have three : charge (sourceForest n S 2) 11 = 3 := congrArg Prod.fst vector
  obtain ⟨branch, _, _, _, _, rare⟩ := sldx_three D large cost three
  obtain ⟨keys, extra⟩ := rare vector
  have shape := (scl_equality D large cost).1
  have limit := sldx_subset D shape vector keys
  obtain ⟨prod, bits, _⟩ := mlw_index D shape
  have index : kdnM n S = 62 :=
    bits.symm.trans ((congrArg fmtBits vector).trans (by decide +kernel : fmtBits sldxExcept = 62))
  have no : 7 ∉ lotChosen n S := by
    intro seven
    have included : insert 7 sldxKeys ⊆ lotChosen n S := insert_subset seven keys
    have fixed : lrwSet false \ insert 7 sldxLimit = lrwSet false \ insert 7 sldxKeys := by
      decide +kernel
    have rem : lrwSet false \ lotChosen n S = lrwSet false \ insert 7 sldxKeys := by
      apply Subset.antisymm
      · intro p pm
        obtain ⟨m, miss⟩ := mem_sdiff.mp pm
        exact mem_sdiff.mpr ⟨m, fun h => miss (included h)⟩
      rw [←fixed]
      intro p pm
      obtain ⟨m, miss⟩ := mem_sdiff.mp pm
      exact mem_sdiff.mpr ⟨m, fun h => miss (limit h)⟩
    have ne : n.factorization 11 ≠ 2 := fun e => (by decide : ¬4 ∣ 2) (e ▸ branch)
    have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
    have outside := sdq_outside D large shape (cost.le.trans (by decide : 13 ≤ 14)) ha
    rw [←bits, ←prod, vector, rem] at outside
    exact sldx_price outside
  refine ⟨index, no, keys, ?_, extra⟩
  intro p pm
  rcases mem_insert.mp (limit pm) with eq|m
  · exact (no (eq ▸ pm)).elim
  exact m

#print axioms sldx_extra
#print axioms sldx_subset
#print axioms sldx_price
#print axioms sldx_exception

end FiveSeedForest
