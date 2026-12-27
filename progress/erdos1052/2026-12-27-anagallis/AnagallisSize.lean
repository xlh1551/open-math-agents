import AnagallisBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

theorem ang_box_card {N : ℕ} (np : 0<N) : (angBox N).card≤9*N := by
  have len : ((N.sqrt:ℤ)+1-(-(N.sqrt:ℤ))).toNat=2*N.sqrt+1 := by omega
  have sp : 0<N.sqrt := Nat.sqrt_pos.mpr np
  have side : 2*N.sqrt+1≤3*N.sqrt := by omega
  rw [angBox, card_product, Int.card_Icc, len]
  calc
    (2*N.sqrt+1)*(2*N.sqrt+1) ≤ (3*N.sqrt)*(3*N.sqrt) := Nat.mul_le_mul side side
    _ = 9*N.sqrt^2 := by ring
    _ ≤ 9*N := Nat.mul_le_mul_left 9 (Nat.sqrt_le' N)

theorem ang_pairs_card (N : ℕ) : (angPairs N).card=∑ d∈angGood N,(angRoots d).card := by
  have disj : (angGood N : Set ℕ).PairwiseDisjoint
      (fun d => ({d} : Finset ℕ) ×ˢ angRoots d) := by
    intro d _ e _ ne
    apply disjoint_left.mpr
    intro z hd he
    have zd := mem_singleton.mp (mem_product.mp hd).1
    have ze := mem_singleton.mp (mem_product.mp he).1
    exact ne (zd.symm.trans ze)
  rw [angPairs, card_biUnion disj]
  simp only [card_product, card_singleton, one_mul]

#print axioms ang_box_card
#print axioms ang_pairs_card

end FiveSeedForest
