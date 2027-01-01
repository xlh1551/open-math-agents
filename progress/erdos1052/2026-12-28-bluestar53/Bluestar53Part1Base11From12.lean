import Bluestar53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- For a fixed multiplicity and base, check all eligible primes and all
other support primes in the indicated half-open interval of levels. -/
def bstPart (s i a b : ℕ) : Prop :=
  ∀ t ∈ Ico a b, ∀ k ∈ bstPrimes s t i, ∀ p ∈ (crlLabels 53).erase s,
    let z := angResidue s (p^7) t
    let x := axpPow z (p^7) 9 (k^(i-1))
    let y := axpPow x (p^7) 9 k
    bstRows x y p (bstCap s t i k) 5 = []

def bstSlice (s i a b lo hi : ℕ) : Prop :=
  ∀ t ∈ Ico a b, ∀ k ∈ ((bstPrimes s t i).filter fun k => lo ≤ k ∧ k < hi), ∀ p ∈ (crlLabels 53).erase s,
    let z := angResidue s (p^7) t
    let x := axpPow z (p^7) 9 (k^(i-1))
    let y := axpPow x (p^7) 9 k
    bstRows x y p (bstCap s t i k) 5 = []

theorem bstPart1Base11From12Slice0 : bstSlice 11 1 12 13 3 79 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice0

theorem bstPart1Base11From12Slice1 : bstSlice 11 1 12 13 79 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice1

theorem bstPart1Base11From12Slice2 : bstSlice 11 1 13 14 3 83 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice2

theorem bstPart1Base11From12Slice3 : bstSlice 11 1 13 14 83 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice3

theorem bstPart1Base11From12Slice4 : bstSlice 11 1 14 15 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice4

theorem bstPart1Base11From12Slice5 : bstSlice 11 1 15 16 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice5

theorem bstPart1Base11From12Slice6 : bstSlice 11 1 16 18 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice6

theorem bstPart1Base11From12Slice7 : bstSlice 11 1 18 22 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice7

theorem bstPart1Base11From12Slice8 : bstSlice 11 1 22 26 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice8

theorem bstPart1Base11From12Slice9 : bstSlice 11 1 26 28 3 512 := by
  unfold bstSlice
  decide +kernel

#print axioms bstPart1Base11From12Slice9

theorem bstPart1Base11From12 : bstPart 11 1 12 28 := by
  intro t tm k km
  obtain ⟨tl,th⟩ := mem_Ico.mp tm
  obtain ⟨kl,kh⟩ := mem_Ico.mp (mem_filter.mp km).1
  by_cases hit0 : t < 13 ∧ k < 79
  · exact bstPart1Base11From12Slice0 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit1 : t < 13
  · exact bstPart1Base11From12Slice1 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit2 : t < 14 ∧ k < 83
  · exact bstPart1Base11From12Slice2 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit3 : t < 14
  · exact bstPart1Base11From12Slice3 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit4 : t < 15
  · exact bstPart1Base11From12Slice4 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit5 : t < 16
  · exact bstPart1Base11From12Slice5 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit6 : t < 18
  · exact bstPart1Base11From12Slice6 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit7 : t < 22
  · exact bstPart1Base11From12Slice7 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  by_cases hit8 : t < 26
  · exact bstPart1Base11From12Slice8 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)
  exact bstPart1Base11From12Slice9 t (mem_Ico.mpr ⟨by omega,by omega⟩) k (mem_filter.mpr ⟨km,⟨by omega,by omega⟩⟩)

#print axioms bstPart1Base11From12

end FiveSeedForest
