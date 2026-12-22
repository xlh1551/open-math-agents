import YellowwoodDecode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] quillAll quillSamples

theorem yellow_count (T : Finset ℕ) (step : YlangStep D a) (dy : D<2^y)
    (bad : ∀i∈T,YlangBad (E+D*i) (2*w)) (size : ∀i∈T,i<2^w)
    (late : ∀i∈T,yellowCut w y<Nat.log 2 (E+D*i)) :
    T.card≤(yellowCodes w).card := by
  have aux : ∀i, ∃ c : YellowCode, i∈T → c∈yellowCodes w ∧ YellowFor E D a w y i c := by
    intro i
    by_cases hi : i∈T
    · obtain ⟨c,hc,ok⟩ := yellow_assign (bad i hi) (size i hi) (late i hi) a
      exact ⟨c,fun _ => ⟨hc,ok⟩⟩
    exact ⟨(0,(0,0),0,0,0,0),fun h => (hi h).elim⟩
  choose f hf using aux
  apply card_le_card_of_injOn f
  · intro i hi
    exact (hf i hi).1
  intro i hi l hl eq
  have hit := (hf i hi).2
  rw [eq] at hit
  exact yellow_injective step dy hit (hf l hl).2

theorem yellow_codes (w : ℕ) :
    33^(w+(w-yellowK (2*w)))*(yellowCodes w).card≤
      2^(57+yellowK (2*w))*40^(w+(w-yellowK (2*w))) := by
  unfold yellowCodes
  simp only [card_product,card_range]
  let h := w-yellowK (2*w)
  let k := yellowK (2*w)
  have bound := Nat.mul_le_mul (quill_samples w)
    (quill_total quillSamples _ quill_samples h)
  calc
    _ = 2^(8+k)*((33^w*(quillSamples w).card)*
        (33^h*(poppyBlocks quillSamples h).card)) := by unfold h k;ring
    _ ≤ 2^(8+k)*((2^23*40^w)*(8*2^23*40^h)) := Nat.mul_le_mul_left _ bound
    _ = _ := by unfold h k;ring

#print axioms yellow_count
#print axioms yellow_codes

end FiveSeedForest
