import VallisneriaCodes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R B b f : ℕ}

attribute [local irreducible] mhnPrior_quillAll

theorem vls_layer_card (br : B+3≤R) (bb : 2*b+1≤B) :
    (vlsLayer R B b).card≤(2*R+1)*8*776057*2^((5*R+17)/18)*2^(B+3) := by
  unfold vlsLayer
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range (2^(b+1)) ×ˢ uroCodes R b) (fun _ hx =>
    vls_row_card (K:=B-(2*b+1)) (by omega) hx)).trans
  rw [sum_const,smul_eq_mul,card_product,card_range]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (uro_codes_card R b))).trans
  rw [show (2:ℕ)^(B+3)=2^(b+1)*2^(b+1)*2^(B-(2*b+1)+2) by
    rw [←pow_add,←pow_add,show b+1+(b+1)+(B-(2*b+1)+2)=B+3 by omega]]
  exact le_of_eq (by ring)

theorem vls_both_card (h : UroBudget R B f) :
    (uroShiftAll R B).card+(vlsAll R B).card≤2^(28+f) := by
  let layers := (range (B+1)).filter (fun b => 2*b+1≤B)
  let limit := (2*R+1)*8*776057*2^((5*R+17)/18)*2^(B+3)
  have half : layers.card≤(B+1)/2 := by
    rw [← card_range ((B+1)/2)]
    apply card_le_card
    intro i hi
    have bound : 2*i+1≤B := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  have total : 2*layers.card≤B+1 := by omega
  have count (layer : ℕ → Finset ℕ) (bound : ∀ i ∈ layers, (layer i).card≤limit) :
      (layers.biUnion layer).card≤layers.card*limit := by
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s:=layers) bound)
  change (layers.biUnion (uroShiftLayer R B)).card+
    (layers.biUnion (vlsLayer R B)).card≤2^(28+f)
  calc
    _ ≤ layers.card*limit+layers.card*limit := Nat.add_le_add
      (count _ (fun _ hi => uro_shift_layer_card h.2.1 (mem_filter.mp hi).2))
      (count _ (fun _ hi => vls_layer_card h.2.1 (mem_filter.mp hi).2))
    _ = (2*layers.card)*limit := by ring
    _ ≤ (B+1)*limit := Nat.mul_le_mul_right _ total
    _ ≤ _ := le_trans (le_of_eq (by dsimp only [limit]; ring)) h.2.2.2.2

#print axioms vls_layer_card
#print axioms vls_both_card

end FiveSeedForest
