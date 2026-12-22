import YlangCode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def ylangIndices (E D b w : ℕ) : Finset ℕ :=
  (range (2^w)).filter fun i => YlangBad (E+D*i) b

attribute [local irreducible] quillAll quillSamples

theorem ylang_count (step : YlangStep D a) (E b w : ℕ) :
    (ylangIndices E D b w).card ≤ (ylangCodes a b w).card+1 := by
  let T := (ylangIndices E D b w).erase 0
  have aux : ∀i, ∃ c : YlangCode, i ∈ T → c ∈ ylangCodes a b w ∧ YlangFor E D a i c := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨ne,mem⟩ := mem_erase.mp hi
      obtain ⟨sz,bad⟩ := mem_filter.mp mem
      obtain ⟨c,hc,ok⟩ := ylang_assign step bad (Nat.pos_of_ne_zero ne) (mem_range.mp sz)
      exact ⟨c,fun _ => ⟨hc,ok⟩⟩
    exact ⟨((0,0),(0,0),0,0,0),fun h => (hi h).elim⟩
  choose f hf using aux
  have bound : T.card ≤ (ylangCodes a b w).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      exact (hf i hi).1
    intro i hi l hl eq
    have hit := (hf i hi).2
    rw [eq] at hit
    exact ylang_injective step hit (hf l hl).2
  have le : ylangIndices E D b w ⊆ insert 0 T := by
    intro i hi
    by_cases no : i = 0
    · exact mem_insert.mpr (.inl no)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨no,hi⟩))
  exact (card_le_card le).trans ((card_insert_le _ _).trans (Nat.add_le_add_right bound _))

theorem ylang_arithmetic (high : 33^w*x ≤ 8*2^23*40^w)
    (low : 33^(R+1)*y ≤ 8*776057*40^(R+1)) (L : ℕ) :
    33^(w+R)*(x*(y*(2*(2*2^(L+1))))+1) ≤ 2^(52+L)*40^(w+R) := by
  have step := Nat.mul_le_mul high low
  have slack : 33^(w+R) ≤ 2^L*40^(w+R) :=
    (Nat.pow_le_pow_left (by decide : 33 ≤ 40) (w+R)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 33)
  calc
    _ = 8*2^L*((33^w*x)*(33^(R+1)*y))+33*33^(w+R) := by ring
    _ ≤ 8*2^L*((8*2^23*40^w)*(8*776057*40^(R+1)))+33*(2^L*40^(w+R)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ step) (Nat.mul_le_mul_left _ slack)
    _ = (8*8*2^23*8*776057*40+33)*(2^L*40^(w+R)) := by ring
    _ ≤ (33*2^52)*(2^L*40^(w+R)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem ylang_bound (step : YlangStep D a) (E b w : ℕ) :
    33^(w+min a b)*(ylangIndices E D b w).card ≤ 2^(52+(b-min a b))*40^(w+min a b) := by
  apply (Nat.mul_le_mul_left _ (ylang_count step E b w)).trans
  unfold ylangCodes
  simp only [card_product,card_range]
  exact ylang_arithmetic (quill_total quillSamples _ quill_samples w)
    (quill_total quillAll _ quill_all_count (min a b+1)) (b-min a b)

#print axioms ylang_count
#print axioms ylang_arithmetic
#print axioms ylang_bound

end FiveSeedForest
