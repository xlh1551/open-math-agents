import Anagallis53Early

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {R n k : ℕ} {S : Finset ℕ}

/-- All primes above the cutoff survive the entire catalogue. We
obtain one early numerator and one terminal state before choosing
either gate. The independent lower bound on the root count is zero. -/
theorem anx_prefix (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (depth : ℕ) (cut : 58000 ≤ R)
    (many : k < ((kdnOutside n S false).filter fun q => R ≤ q).card) :
    ∃ u j x y J h, k+1 ≤ h ∧ h ≤ j ∧
      anxState (k+1) R n S (adoPrefix n S) 58000 j h 0 x y J ∧
      ∀ (early : ℕ → Bool) (finish : NglFinish), early u = true →
        anxFront (k+1) R early finish depth zzpRows (nmxBuild 58000 zzpRows)
          (38-(k+1)) (tgnP trfBase) (tgnQ trfBase) trfKeys = true →
        finish j x y J = true := by
  have retain (Y : Finset ℕ) (sub : Y ⊆ adoPrefix n S) :
      k < ((kdnOutside n S false \ Y).filter fun q => R ≤ q).card := by
    apply many.trans_le
    apply card_le_card
    intro q qm
    obtain ⟨m, big⟩ := mem_filter.mp qm
    have miss : q ∉ Y := fun h => (mem_filter.mp (sub h)).2.not_ge (cut.trans big)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨m, miss⟩, big⟩
  have far := retain trfBase (zzp_catalogue D large cost at60).1
  have tests := zzp_tests D large cost at60 cut far
  have start := zzp_start D large cost at60 tests
  obtain ⟨u,j,x,y,J,r,price,tail,all⟩ :=
    anx_joint (J := trfKeys) depth zzp_table start (tgn_price trfBase)
  have room : k+1 ≤ ((adoRest n S).filter fun q => R ≤ q).card :=
    retain (adoPrefix n S) (fun _ m => m)
  exact ⟨u,j,x,y,J,(adoRest n S).card, room.trans (card_le_card (filter_subset _ _)),
    (ado_budget D large cost at60 tail).1,
    ⟨⟨rfl, Nat.zero_le _, r, price, tail⟩, room⟩, all⟩

#print axioms anx_prefix

end FiveSeedForest
