import Osmanthus53Small

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 120000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem osx_reject (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) (f : ℕ) :
    ¬olvReached (osxRun f 22000) b n S 22000 := by
  rintro ⟨j,u,v,J,r,rep,tail,test⟩
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  obtain ⟨_,_,_,cover,_⟩ := myx_complete D large shape cost ha
  exact osx_sound D large shape ha hb cover f ⟨r,tail,rep⟩ test

theorem osx_g21 : ∀ z ∈ mmxHighGroups, z.1 = (1,5,3,1,2) →
    nglCheck (olvWrap false z.1 (osxRun 2 22000)) false z.1 z.2 = true := by
  decide +kernel

def osxRemaining (b : Bool) : List ChvVector :=
  if b then olxRemaining true
  else [(0,4,2,3,3), (0,4,3,3,2), (1,2,2,4,3), (1,2,5,2,2)]

/-- Three low and four high vectors remain. Each still has the same
transfer to every stronger reduced-fraction search. -/
theorem osx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    h ∈ osxRemaining b ∧ ∃ M, (h,M) ∈ mmxGroups b ∧ ∀ finish : NglFinish,
      nglCheck (olvWrap b h finish) b h M = true → olvReached finish b n S 22000 := by
  intro h
  obtain ⟨left,M,hit,transfer⟩ := olx_complete D large shape cost ha
  refine ⟨?_, M, hit, transfer⟩
  cases b with
  | true => exact left
  | false =>
    have split : ∀ v ∈ olxRemaining false, v = (1,5,3,1,2) ∨ v ∈ osxRemaining false := by
      decide +kernel
    rcases split h left with eq|keep
    · exact (osx_reject D large shape cost ha 2 (transfer _ (osx_g21 (h,M) hit eq))).elim
    exact keep

#print axioms osx_reject
#print axioms osx_g21
#print axioms osx_complete

end FiveSeedForest
