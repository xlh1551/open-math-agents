import Papaver53G19
import Papaver53G09
import Papaver53G17

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

def ppvVector (b : Bool) : ChvVector :=
  if b then (1,3,2,2,4) else (0,4,3,3,2)

def ppvMasks (b : Bool) : List (List ℕ) :=
  if b then (mmxLowGroups[7]!).2 else (mmxHighGroups[1]!).2

theorem ppv_unique (b : Bool) : ∀ z ∈ mmxGroups b, z.1 = ppvVector b → z.2 = ppvMasks b := by
  cases b <;> decide +kernel

theorem ppv_low : ∀ z ∈ mmxLowGroups, z.1 = (1,3,3,2,3) →
    pnxPiece true z.1 z.2 [] = true := by
  have unique : ∀ z ∈ mmxLowGroups, z.1 = (1,3,3,2,3) → z.2 = (mmxLowGroups[8]!).2 := by
    decide +kernel
  intro z hit eq
  rw [unique z hit eq, eq]
  exact ppv_g09

theorem ppv_high : ∀ z ∈ mmxHighGroups, z.1 = (1,2,5,2,2) ∨ z.1 = (1,2,2,4,3) →
    pnxPiece false z.1 z.2 [] = true := by
  have first : ∀ z ∈ mmxHighGroups, z.1 = (1,2,5,2,2) → z.2 = (mmxHighGroups[7]!).2 := by
    decide +kernel
  have second : ∀ z ∈ mmxHighGroups, z.1 = (1,2,2,4,3) → z.2 = (mmxHighGroups[5]!).2 := by
    decide +kernel
  intro z hit eq
  rcases eq with a | d
  · rw [first z hit a, a]
    exact ppv_g19
  rw [second z hit d, d]
  exact ppv_g17

/-- A single explicit vector and mask list per branch remain after the
three split decisions. The transfer still accepts any continuation. -/
theorem ppv_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    chvVector (sourceForest n S 2) 53 = ppvVector b ∧ ∀ finish : NglFinish,
      nglCheck (olvWrap b (ppvVector b) finish) b (ppvVector b) (ppvMasks b) = true →
        olvReached finish b n S 22000 := by
  let h := chvVector (sourceForest n S 2) 53
  obtain ⟨left,M,hit,transfer⟩ := pae_complete D large shape cost ha
  have vector : h = ppvVector b := by
    cases b with
    | true =>
      have split : ∀ v ∈ paeRemaining true, v = (1,3,3,2,3) ∨ v = ppvVector true := by
        decide +kernel
      rcases split h left with eq|keep
      · exact (pnx_complete D large shape cost ha transfer (ppv_low (h,M) hit eq)).elim
      exact keep
    | false =>
      have split : ∀ v ∈ paeRemaining false,
          (v = (1,2,5,2,2) ∨ v = (1,2,2,4,3)) ∨ v = ppvVector false := by
        decide +kernel
      rcases split h left with eq|keep
      · exact (pnx_complete D large shape cost ha transfer (ppv_high (h,M) hit eq)).elim
      exact keep
  have masks : M = ppvMasks b := ppv_unique b (h,M) hit vector
  refine ⟨vector, ?_⟩
  rw [←vector, ←masks]
  exact transfer

#print axioms ppv_unique
#print axioms ppv_low
#print axioms ppv_high
#print axioms ppv_complete

end FiveSeedForest
