import CalatheaComplete
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def clnMarks (d : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((range (cltCut d+1)) ×ˢ (univ : Finset (↥S → Fin d))).image
    (fun w => 2^w.1*(∏ s∈S,s^(if h : s∈S then (w.2 ⟨s,h⟩).val else 0))-1)

theorem cln_mem {S : Finset ℕ} {d i r : ℕ} (_shape : Shape S) (v : ℕ → ℕ)
    (cut : i≤cltCut d) (small : ∀ s∈S,v s<d)
    (eq : r+1=2^i*(∏ s∈S,s^v s)) : r∈clnMarks d S := by
  let g : ↥S → Fin d := fun s => ⟨v s.val,small _ s.property⟩
  refine mem_image.mpr ⟨(i,g),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le cut),mem_univ _⟩,?_⟩
  have same : (∏ s∈S,s^(if h : s∈S then (g ⟨s,h⟩).val else 0)) = ∏ s∈S,s^v s := by
    apply prod_congr rfl
    intro s sm
    rw [dif_pos sm]
  dsimp only
  rw [same,←eq,Nat.add_sub_cancel]

theorem cln_card {S : Finset ℕ} {d : ℕ} (shape : Shape S) :
    (clnMarks d S).card≤(cltCut d+1)*d^5 := by
  have count : S.card=5 := by rcases shape with rfl|rfl <;> decide
  unfold clnMarks
  apply card_image_le.trans
  rw [card_product,card_range,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,count]

theorem cln_height (d : ℕ) : 2*d*cltB d<2^(cltCut d) := by
  have h : d≤(2:ℕ)^d := Nat.lt_two_pow_self.le
  have p : cltB d≤11*2^(7*d) := by
    unfold cltB
    rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  calc
    _ ≤ 2*2^d*(11*2^(7*d)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) p
    _ = 22*2^(8*d) := by
      rw [show 8*d=d+7*d by omega,pow_add]
      ring
    _ < 2^7*2^(8*d) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by unfold cltCut;rw [←pow_add,Nat.add_comm 7]

#print axioms cln_mem
#print axioms cln_card
#print axioms cln_height

end FiveSeedForest
