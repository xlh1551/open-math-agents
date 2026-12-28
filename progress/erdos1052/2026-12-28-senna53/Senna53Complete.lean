import Senna53Bound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

/-- Beyond the forced fourteen keys only 241 can still fit the five
charges. One prime power in the shifted product rules out each other key. -/
theorem snn_extra : ∀ p ∈ lotKeys, p ∉ insert 241 snnKeys →
    ∃ s ∈ crlLabels 53, s^(fmtGet snnFive s + 1) ∣ ∏ q ∈ insert p snnKeys, (q+1) := by
  decide +kernel

theorem snn_subset (D : Data n S) (shape : S = crlLabels 53)
    (vector : chvVector (sourceForest n S 2) 53 = snnFive)
    (keys : snnKeys ⊆ lotChosen n S) :
    lotChosen n S ⊆ insert 241 snnKeys := by
  intro p pm
  by_contra absent
  obtain ⟨s, sm, dv⟩ := snn_extra p (mem_inter.mp pm).2 absent
  have prime := ((D.repeated s).mp (by rwa [shape])).1
  have extra : insert p snnKeys ⊆ lotChosen n S := insert_subset pm keys
  have inc : insert p snnKeys ⊆ sourceForest n S 2 :=
    fun _ m => mem_of_mem_erase (lot_inside n S (extra m))
  have pos : 0 < ∏ q ∈ sourceForest n S 2, (q+1) :=
    prod_pos (fun q _ => Nat.succ_pos q)
  have bad : fmtGet snnFive s + 1 ≤ charge (sourceForest n S 2) s :=
    (prime.pow_dvd_iff_le_factorization pos.ne').mp
      (dv.trans (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) inc))
  rw [←vector, fmt_get _ sm] at bad
  exact (Nat.lt_irrefl _ bad)

/-- Adding 241 would leave too few discounts in the high outside price. -/
theorem snn_price :
    ¬ lrwRate^16 * (hthTail 11 23 * cinPair false *
      (csmRatio (fmtBits snnFive) (chvProduct 53 snnFive) *
        ∏ q ∈ lrwSet false \ insert 241 snnKeys, lrwW q)) ≤
        lrwRate^(fmtBits snnFive) * csmU false := by
  decide +kernel

/-- The equality determines all the selected keys, without asserting
that the finite key list exhausts every terminal of the forest. -/
theorem snn_equality (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (five : charge (sourceForest n S 2) 11 = 5) :
    4 ∣ n.factorization 11 ∧ chvVector (sourceForest n S 2) 53 = snnFive ∧
      kdnM n S = 57 ∧ lotChosen n S = snnKeys := by
  obtain ⟨shape,branch⟩ := scl_equality D large cost
  obtain ⟨ne,_,_,sharp⟩ := snn_tail D large cost (by omega)
  obtain ⟨vector,keys⟩ := sharp five
  obtain ⟨prod,bits,_⟩ := mlw_index D shape
  have index : kdnM n S = 57 :=
    bits.symm.trans ((congrArg fmtBits vector).trans (by decide +kernel : fmtBits snnFive = 57))
  refine ⟨branch.resolve_left ne, vector, index, Subset.antisymm ?_ keys⟩
  intro p pm
  have limit := snn_subset D shape vector keys
  rcases mem_insert.mp (limit pm) with eq|hit
  · subst p
    have full : lotChosen n S = insert 241 snnKeys :=
      Subset.antisymm limit (insert_subset pm keys)
    have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
    have outside := sdq_outside D large shape (cost.le.trans (by decide : 13 ≤ 14)) ha
    rw [←bits, ←prod, vector, full] at outside
    exact (snn_price outside).elim
  exact hit

#print axioms snn_extra
#print axioms snn_subset
#print axioms snn_price
#print axioms snn_equality

end FiveSeedForest
