import ZelkovaDivide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zelk_fiber {T : Finset ℕ} (step : YlangStep D a) (room : a ≤ A)
    (data : ∀ i ∈ T, ∃ x, ZelkPoint E D A w s r b u i x) :
    ∃ M : ℕ, 0 < M ∧ M < 2^(w+2*A+2) ∧ T.card ≤ M.divisors.card := by
  by_cases small : T.card ≤ 1
  · refine ⟨1,by decide,one_lt_pow₀ (by decide) (by omega),?_⟩
    simpa using small
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (by omega : 1 < T.card)
  have aux : ∀ l, ∃ z, l ∈ T → ZelkPoint E D A w s r b u l z := by
    intro l
    by_cases hl : l ∈ T
    · obtain ⟨z,hz⟩ := data l hl
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hl h).elim⟩
  choose k hk using aux
  have one := hk i hi
  have two := hk j hj
  obtain ⟨pos,lim⟩ := zelk_anchor one two ne
  refine ⟨_,pos,lim,card_le_card_of_injOn k ?_ ?_⟩
  · intro l hl
    exact Nat.mem_divisors.mpr ⟨zelk_divide (zelk_line step room one two (hk l hl)),pos.ne'⟩
  intro l hl m hm eq
  have point := hk l hl
  rw [eq] at point
  exact zelk_unique step room point (hk m hm)

#print axioms zelk_fiber

end FiveSeedForest
