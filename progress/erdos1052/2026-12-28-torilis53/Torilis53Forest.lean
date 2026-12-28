import Torilis53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n r : ℕ} {S : Finset ℕ}

/-- Every unselected terminal is free once the supplier spends
the one remaining support charge at a nonterminal vertex. -/
theorem trx_tail (D : Data n S)
    (free : arn_terminals (anchorForest n S) \ lotChosen n S ⊆ cedFree n S) :
    lotTail ≤ ∏ p ∈ arn_terminals (anchorForest n S) \ lotChosen n S, llbY p := by
  let L := arn_terminals (anchorForest n S) \ lotChosen n S
  have pr (p : ℕ) (pm : p ∈ L) := (ced_form D (free pm)).1.one_lt
  have miss (p : ℕ) (pm : p ∈ L) : p ∉ lotKeys :=
    fun key => (mem_sdiff.mp pm).2 (mem_inter.mpr ⟨(mem_sdiff.mp pm).1, key⟩)
  have first : L.erase 131071 ⊆ L := erase_subset _ _
  have second : (L.erase 131071).erase 524287 ⊆ L := (erase_subset _ _).trans first
  unfold lotTail
  refine lot_remove pr (by decide : 1 < 131071) ?_
  refine lot_remove (fun p h => pr p (first h)) (by decide : 1 < 524287) ?_
  exact lot_series D (second.trans free) (fun _ h => miss _ (second h)) (by simp) (by simp)

/-- Use the existing single-child comparison away from the supplier.
For the supplier use the discounted debit. -/
theorem trx_local (D : Data n S) (shape : S = crlLabels 53)
    (vector : chvVector (sourceForest n S 2) 53 = tmxL23.1)
    (inside : tlxT.toFinset ⊆ sourceForest n S 2)
    (rm : r ∈ sourceForest n S 2 \ tlxT.toFinset) (ne : r ≠ 82483)
    (rem : r % 8 = 3) (hit : 17 ∣ r+1) :
    (∏ q ∈ arn_terminals (anchorForest n S), llbY q) ≤
      trxRate * arnRatio (anchorForest n S) := by
  have nn : 0 ≤ arnRatio (anchorForest n S) := prod_nonneg fun _ _ => by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (trx_sum r (anchorForest n S \ arn_terminals (anchorForest n S))) nn)
  apply llb_complete D shape (chr_anchor n S) (fun p _ => trx_debit r p)
  intro q key k short p pm edge
  have pr := (ced_spec D ((chr_anchor n S).1 pm)).1
  by_cases eq : p = r
  · subst p
    rw [trxDebit, if_pos rfl]
    exact trx_price pr ne rem hit key short edge
  have miss : p ∉ tlxT.toFinset :=
    fun mem => trx_keys q key p mem (by rw [edge]; exact dvd_mul_right _ _)
  have avoid := trx_other vector inside rm hit
    (mem_sdiff.mpr ⟨mem_of_mem_erase pm, miss⟩) eq
  have debit : llpDebit p = 1 := by
    apply prod_eq_one
    intro s sm
    rw [Nat.factorization_eq_zero_of_not_dvd (avoid s sm), pow_zero]
  have single := llp_single key short pr edge
  rw [debit] at single
  rw [trxDebit, if_neg eq]
  exact single

theorem trx_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (vector : chvVector (sourceForest n S 2) 53 = tmxL23.1)
    (exactKeys : lotChosen n S = tlxT.toFinset) :
    lotTail * (∏ q ∈ tlxT.toFinset, llbY q) ≤ trxRate * arnRatio (anchorForest n S) := by
  obtain ⟨r, am, away, ne, rem, z, sm, dv⟩ := trx_supplier D large
  have inside : tlxT.toFinset ⊆ sourceForest n S 2 := by
    rw [←exactKeys]
    exact fun _ m => mem_of_mem_erase (lot_inside n S m)
  have rm : r ∈ sourceForest n S 2 \ tlxT.toFinset := by
    rw [←exactKeys]
    exact mem_sdiff.mpr ⟨mem_of_mem_erase am, fun m => away (mem_inter.mp m).2⟩
  rw [shape] at sm
  have use17 : z = 17 := (trx_budget vector inside sm
    (dv.trans (dvd_prod_of_mem (fun p : ℕ => p+1) rm))).1
  subst z
  have branch := trx_branch D shape vector inside rm away rem dv
  have free : arn_terminals (anchorForest n S) \ lotChosen n S ⊆ cedFree n S := by
    intro p pm
    obtain ⟨leaf, miss⟩ := mem_sdiff.mp pm
    have np : p ≠ r := fun eq => branch (eq ▸ leaf)
    rw [exactKeys] at miss
    have other := trx_other vector inside rm dv
      (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp leaf).1, miss⟩) np
    refine mem_filter.mpr ⟨leaf, ?_⟩
    rintro ⟨s, mem, hit⟩
    rw [shape] at mem
    exact other s mem hit
  have sel : lotChosen n S ⊆ arn_terminals (anchorForest n S) := inter_subset_left
  have nn : 0 ≤ ∏ q ∈ lotChosen n S, llbY q := prod_nonneg fun _ h =>
    (llb_y_pos (ced_spec D ((chr_anchor n S).1 (lot_inside n S h))).1.one_lt).le
  rw [←exactKeys]
  apply (mul_le_mul_of_nonneg_right (trx_tail D free) nn).trans
  rw [prod_sdiff sel]
  exact trx_local D shape vector inside rm ne rem dv

#print axioms trx_tail
#print axioms trx_local
#print axioms trx_binary

end FiveSeedForest
