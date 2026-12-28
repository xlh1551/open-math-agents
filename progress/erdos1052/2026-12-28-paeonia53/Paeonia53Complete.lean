import Paeonia53Run

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem pae_g05 : ∀ z ∈ mmxLowGroups, z.1 = (0,5,1,3,3) →
    paeCheck paePlain 1 true z.1 z.2 = true := by
  decide +kernel

theorem pae_g12 : ∀ z ∈ mmxHighGroups, z.1 = (0,4,2,3,3) →
    paeCheck paePlain 2 false z.1 z.2 = true := by
  decide +kernel

def paeRemaining (b : Bool) : List ChvVector :=
  if b then [(1,3,2,2,4), (1,3,3,2,3)]
  else [(0,4,3,3,2), (1,2,2,4,3), (1,2,5,2,2)]

/-- Two low and three high vectors remain after the first decisions
using generated shifted products beyond the fixed catalogue. -/
theorem pae_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    h ∈ paeRemaining b ∧ ∃ M, (h,M) ∈ mmxGroups b ∧ ∀ finish : NglFinish,
      nglCheck (olvWrap b h finish) b h M = true → olvReached finish b n S 22000 := by
  intro h
  obtain ⟨left,M,hit,transfer⟩ := osx_complete D large shape cost ha
  refine ⟨?_, M, hit, transfer⟩
  cases b with
  | true =>
    have split : ∀ v ∈ osxRemaining true, v = (0,5,1,3,3) ∨ v ∈ paeRemaining true := by
      decide +kernel
    rcases split h left with eq|keep
    · exact (pae_reject D large shape cost ha pae_plain 1 (transfer _ (pae_g05 (h,M) hit eq))).elim
    exact keep
  | false =>
    have split : ∀ v ∈ osxRemaining false, v = (0,4,2,3,3) ∨ v ∈ paeRemaining false := by
      decide +kernel
    rcases split h left with eq|keep
    · exact (pae_reject D large shape cost ha pae_plain 2 (transfer _ (pae_g12 (h,M) hit eq))).elim
    exact keep

#print axioms pae_g05
#print axioms pae_g12
#print axioms pae_complete

end FiveSeedForest
