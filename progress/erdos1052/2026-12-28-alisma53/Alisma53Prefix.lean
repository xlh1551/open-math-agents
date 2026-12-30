import Alisma53Visit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

variable {n K R k e x y : ℕ} {S O : Finset ℕ}
    {rows : List MyxRow} {zs J : List ℕ} {r : ℚ}

/-- A single catalogue path works simultaneously for every successful
continuation. Its exact numerator can therefore be used to partition
the computation, even when several unreduced prices would be possible. -/
theorem ali_joint (table : nmxTable 58000 rows zs = true)
    (ok : zzpPossible K R O rows e r J.toFinset) (price : gerRep x y r) :
    ∃ (j a b : ℕ) (A : List ℕ) (s : ℚ), gerRep a b s ∧
      nerTail false 60 O (nrxPrefix O 58000) 58000 j s A.toFinset ∧
      ∀ finish : NglFinish, zzpRun finish K R rows zs e x y J = true →
        finish j a b A = true := by
  induction rows generalizing zs e x y J r with
  | nil =>
    refine ⟨e+K, x, y, J, r, price, zzp_leaf ok, ?_⟩
    intro finish test
    rwa [zzpRun, zzp_cut table ok price, Bool.false_or] at test
  | cons row rows ih =>
    obtain ⟨p,c,C⟩ := row
    have tail := nmx_tail table
    rcases zzp_split ok with skip|⟨le, kids, take⟩
    · obtain ⟨j,a,b,A,s,rep,state,all⟩ := ih tail skip price
      refine ⟨j,a,b,A,s,rep,state,?_⟩
      intro finish test
      rw [zzpRun, zzp_cut table ok price, Bool.false_or, Bool.and_eq_true] at test
      exact all finish test.1
    have keep : [] ∈ nglMasks p [[]] := ngl_masks (by simp) (by simp)
    rw [←ngl_free] at take
    obtain ⟨j,a,b,A,s,rep,state,all⟩ := ih tail take (nmx_update price p)
    refine ⟨j,a,b,A,s,rep,state,?_⟩
    intro finish test
    rw [zzpRun, zzp_cut table ok price, Bool.false_or, Bool.and_eq_true,
      ngl_stop le keep kids, Bool.false_or] at test
    exact all finish test.2

/-- Under a contradictory root count the common catalogue path gives
one initial state for all pieces. Each successful piece must therefore
pass its own continuation on precisely this state. -/
theorem ali_prefix (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : k < (adoRoots n S).card) :
    ∃ j x y J h, k+1 ≤ h ∧ h ≤ j ∧
      ord53State n S (adoPrefix n S) 58000 j h (k+1) x y J ∧
      ∀ finish : NglFinish, zzpRoot finish (k+1) (2^24) = true → finish j x y J = true := by
  have far : k < ((kdnOutside n S false \ trfBase).filter fun q => 2^24 ≤ q).card := by
    apply many.trans_le
    apply card_le_card
    intro q qm
    obtain ⟨m, big⟩ := ado_root_mem D large cost at60 qm
    have miss : q ∉ trfBase := fun h =>
      (trf_size.2 q h).not_ge ((by decide : 2887 ≤ 2^24).trans big.le)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp m).1, miss⟩, big.le⟩
  have tests := zzp_tests D large cost at60 (by decide : 58000 ≤ 2^24) far
  have start := zzp_start D large cost at60 tests
  obtain ⟨j,x,y,J,r,price,tail,all⟩ :=
    ali_joint (J := trfKeys) zzp_table start (tgn_price trfBase)
  have sub : adoRoots n S ⊆ adoRest n S := fun _ qm => (ado_root_mem D large cost at60 qm).1
  have left : adoRoots n S ⊆ adoRoots n S \ adoPrefix n S := fun _ qm =>
    mem_sdiff.mpr ⟨qm, (mem_sdiff.mp (sub qm)).2⟩
  have room : k+1 ≤ (adoRoots n S).card := many
  exact ⟨j,x,y,J,(adoRest n S).card, room.trans (card_le_card sub),
    (ado_budget D large cost at60 tail).1,
    ⟨rfl, room.trans (card_le_card left), r, price, tail⟩, all⟩

#print axioms ali_joint
#print axioms ali_prefix

end FiveSeedForest
