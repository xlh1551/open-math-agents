import OncidiumCode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {T U d e : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

noncomputable def oncSet (T U : ℕ) : Finset ℕ :=
  (range (2^(T+1))).filter fun e =>
    Nat.log 2 e≤T ∧ ∃ d, PoppyBad e d ∧ elmDistance e (2*bayWidth d)≤U

theorem onc_mem : e∈oncSet T U ↔
    Nat.log 2 e≤T ∧ ∃ d, PoppyBad e d ∧ elmDistance e (2*bayWidth d)≤U := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr ?_,h⟩⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) e).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h.1))

theorem onc_empty (small : T+U<12) : (oncSet T U).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨st,d,bad,_⟩ := onc_mem.mp he
  have := onc_gap bad
  omega

theorem onc_count (T U : ℕ) :
    33^((T+U-12)/2)*(oncSet T U).card≤2^31*40^((T+U-12)/2) := by
  have aux : ∀ e, ∃ d, e∈oncSet T U → PoppyBad e d ∧ elmDistance e (2*bayWidth d)≤U := by
    intro e
    by_cases he : e∈oncSet T U
    · obtain ⟨d,hd⟩ := (onc_mem.mp he).2
      exact ⟨d,fun _ => hd⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose f hf using aux
  let g := fun e => (e,f e)
  have gi : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  rw [←card_image_of_injective (oncSet T U) gi]
  apply onc_pair_count
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (hf e he).1
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (onc_mem.mp he).1
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact (hf e he).2

#print axioms onc_mem
#print axioms onc_empty
#print axioms onc_count

end FiveSeedForest
