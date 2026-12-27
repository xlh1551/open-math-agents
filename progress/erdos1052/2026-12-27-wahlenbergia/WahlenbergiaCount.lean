import WahlenbergiaCodes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R B b f : ℕ}

attribute [local irreducible] mhnPrior_quillAll

theorem whg_layer_card (neg : Bool) (br : B+3≤R) (bb : 3*b+4≤B) :
    (whgLayer neg R B b).card≤(2*R+1)*8*776057*2^((5*R+17)/18)*2^(B+3) := by
  unfold whgLayer
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range (2^(b+2)) ×ˢ (range (2^(b+1)) ×ˢ uroCodes R b))
    (fun _ hx => whg_row_card neg (K:=B-(3*b+4)) (by omega) hx)).trans
  simp only [sum_const,smul_eq_mul,card_product,card_range]
  apply (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (uro_codes_card R b)))).trans
  rw [show (2:ℕ)^(B+3)=2^(b+2)*2^(b+1)*2^(b+1)*2^(B-(3*b+4)+2)*2^1 by
    simp only [← pow_add]
    congr 1
    omega]
  exact le_of_eq (by ring)

theorem whg_both_card (h : UroBudget R B f) :
    3*((whgAll false R B).card+(whgAll true R B).card)≤2*2^(28+f) := by
  let layers := (range (B+1)).filter (fun b => 3*b+4≤B)
  let limit := (2*R+1)*8*776057*2^((5*R+17)/18)*2^(B+3)
  have third : layers.card≤(B+1)/3 := by
    rw [← card_range ((B+1)/3)]
    apply card_le_card
    intro i hi
    have bound : 3*i+4≤B := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  have total : 3*layers.card≤B+1 := by omega
  have count (layer : ℕ → Finset ℕ) (bound : ∀ i ∈ layers, (layer i).card≤limit) :
      (layers.biUnion layer).card≤layers.card*limit := by
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s:=layers) bound)
  change 3*((layers.biUnion (whgLayer false R B)).card+
    (layers.biUnion (whgLayer true R B)).card)≤2*2^(28+f)
  calc
    _ ≤ 3*(layers.card*limit+layers.card*limit) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (count _ (fun _ hi => whg_layer_card false h.2.1 (mem_filter.mp hi).2))
      (count _ (fun _ hi => whg_layer_card true h.2.1 (mem_filter.mp hi).2)))
    _ = 2*((3*layers.card)*limit) := by ring
    _ ≤ 2*((B+1)*limit) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ total)
    _ ≤ _ := Nat.mul_le_mul_left _ (le_trans (le_of_eq (by dsimp only [limit]; ring)) h.2.2.2.2)

#print axioms whg_layer_card
#print axioms whg_both_card

end FiveSeedForest
