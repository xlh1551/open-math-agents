import Wisteria53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n p : ℕ} {S : Finset ℕ}

/-- At the original prime exponent every root of the quotient
has the same order, and none belongs to the selected keys. -/
theorem wdr_root (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ (arnU (padicValNat 2 n)).primeFactors) :
    p.Prime ∧ p ∈ anchorForest n S \ lotChosen n S ∧
      p % 6 = 1 ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧
      padicValNat 2 n ∣ p-1 ∧ 2 * padicValNat 2 n < p := by
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp pm
  have ep := (wst_complete D large cost at60).1
  have seed := arn_start D
  obtain ⟨inside, ord, bound⟩ := aph_factor D seed.base ep seed.odd (arn_identity seed.odd) pr dv
  have hit := dv.trans (arn_factor seed.odd)
  have mem : p ∈ anchorForest n S := by
    refine mem_erase.mpr ⟨by omega, ?_⟩
    unfold sourceForest
    rw [canopy_seed]
    exact inside
  have miss : p ∉ lotChosen n S := by
    intro selected
    have key : p ∈ insert 13567 tgnFixed := by
      rcases ((trx_complete D large cost).2 at60).2.2 with h|h <;> rw [h] at selected
      · exact mem_insert_of_mem (mem_insert_of_mem
          (mem_insert_of_mem (mem_union_right _ selected)))
      rcases mem_insert.mp selected with eq | keep
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_of_mem (mem_union_right _ keep)))
    exact tul_not_root D (tul_seven D large cost at60) key pr (by omega) hit
  let : Fact p.Prime := ⟨pr⟩
  have nz : (-2 : ZMod p) ≠ 0 := by
    intro h
    have zero : ((2:ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    have le := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    omega
  have div : padicValNat 2 n ∣ p-1 :=
    ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  exact ⟨pr, mem_sdiff.mpr ⟨mem, miss⟩, (ced_spec D ((chr_anchor n S).1 mem)).2,
    aph_eight pr (by omega) seed.odd hit, div, bound⟩

#print axioms wdr_root

end FiveSeedForest
