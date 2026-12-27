import XanthorhizaCodes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R B b f : ℕ}

attribute [local irreducible] mhnPrior_quillAll

theorem xrh_ilayer_card (br : B+3≤R) (bb : 2*b+1≤B) :
    (xrhILayer R B b).card≤(2*R+1)*8*776057*2^((5*R+17)/18)*2^(B+3) := by
  unfold xrhILayer
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range (2^(b+1)) ×ˢ uroCodes R b) (fun _ hx =>
    xrh_irow_card (K:=B-(2*b+1)) (by omega) hx)).trans
  rw [sum_const,smul_eq_mul,card_product,card_range]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (uro_codes_card R b))).trans
  rw [show (2:ℕ)^(B+3)=2^(b+1)*2^(b+1)*2^(B-(2*b+1)+2) by
    rw [←pow_add,←pow_add,show b+1+(b+1)+(B-(2*b+1)+2)=B+3 by omega]]
  exact le_of_eq (by ring)

theorem xrh_flayer_card (br : B+3≤R) (bb : 3*b+4≤B) :
    (xrhFLayer R B b).card≤(2*R+1)*8*776057*2^((5*R+17)/18)*2^(B+3) := by
  unfold xrhFLayer
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range (2^(b+2)) ×ˢ (range (2^(b+1)) ×ˢ uroCodes R b))
    (fun _ hx => xrh_frow_card (K:=B-(3*b+4)) (by omega) hx)).trans
  simp only [sum_const,smul_eq_mul,card_product,card_range]
  apply (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (uro_codes_card R b)))).trans
  rw [show (2:ℕ)^(B+3)=2^(b+2)*2^(b+1)*2^(b+1)*2^(B-(3*b+4)+2)*2^1 by
    simp only [← pow_add]
    congr 1
    omega]
  exact le_of_eq (by ring)

theorem xrh_iall_card (h : UroBudget R B f) : (xrhIAll R B).card≤2^(28+f) := by
  unfold xrhIAll
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=(range (B+1)).filter fun b => 2*b+1≤B)
    (fun _ hb => xrh_ilayer_card h.2.1 (mem_filter.mp hb).2)).trans
  rw [sum_const,smul_eq_mul]
  have layers : ((range (B+1)).filter fun b => 2*b+1≤B).card≤B+1 := by
    simpa only [card_range] using card_filter_le (range (B+1)) (fun b => 2*b+1≤B)
  apply (Nat.mul_le_mul_right _ layers).trans
  exact (le_of_eq (by ring)).trans h.2.2.2.2

theorem xrh_fall_card (h : UroBudget R B f) : (xrhFAll R B).card≤2^(28+f) := by
  unfold xrhFAll
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=(range (B+1)).filter fun b => 3*b+4≤B)
    (fun _ hb => xrh_flayer_card h.2.1 (mem_filter.mp hb).2)).trans
  rw [sum_const,smul_eq_mul]
  have layers : ((range (B+1)).filter fun b => 3*b+4≤B).card≤B+1 := by
    simpa only [card_range] using card_filter_le (range (B+1)) (fun b => 3*b+4≤B)
  apply (Nat.mul_le_mul_right _ layers).trans
  exact (le_of_eq (by ring)).trans h.2.2.2.2

#print axioms xrh_ilayer_card
#print axioms xrh_flayer_card
#print axioms xrh_iall_card
#print axioms xrh_fall_card

end FiveSeedForest
