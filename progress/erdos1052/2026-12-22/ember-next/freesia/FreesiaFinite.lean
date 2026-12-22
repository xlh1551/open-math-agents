import FreesiaTableC

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem freesia_table (top : v<29) (sm : |r|≤180) : freesiaCheck v r=true := by
  have le := abs_le.mp sm
  let i : Fin 361 := ⟨(r+180).toNat,by omega⟩
  have rep : (i.val:ℤ)-180=r := by unfold i;simp;omega
  rw [←rep]
  have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 ∨ v=19 ∨ v=20 ∨ v=21 ∨ v=22 ∨ v=23 ∨ v=24 ∨ v=25 ∨ v=26 ∨ v=27 ∨ v=28 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact freesia_row0 i
  · exact freesia_row1 i
  · exact freesia_row2 i
  · exact freesia_row3 i
  · exact freesia_row4 i
  · exact freesia_row5 i
  · exact freesia_row6 i
  · exact freesia_row7 i
  · exact freesia_row8 i
  · exact freesia_row9 i
  · exact freesia_row10 i
  · exact freesia_row11 i
  · exact freesia_row12 i
  · exact freesia_row13 i
  · exact freesia_row14 i
  · exact freesia_row15 i
  · exact freesia_row16 i
  · exact freesia_row17 i
  · exact freesia_row18 i
  · exact freesia_row19 i
  · exact freesia_row20 i
  · exact freesia_row21 i
  · exact freesia_row22 i
  · exact freesia_row23 i
  · exact freesia_row24 i
  · exact freesia_row25 i
  · exact freesia_row26 i
  · exact freesia_row27 i
  · exact freesia_row28 i

theorem freesia_finite (H : FreesiaData d j v q r) (top : v<29) : False := by
  have check := freesia_table top H.sm
  have cast : 1+2*(((2:ℤ)^v-r)^2).toNat=q := by
    have non := sq_nonneg ((2:ℤ)^v-r)
    have : (1:ℤ)+2*(((2:ℤ)^v-r)^2).toNat=q := by
      rw [Int.toNat_of_nonneg non]
      exact H.val.symm
    exact_mod_cast this
  simp only [freesiaCheck,cast,Bool.or_eq_true,beq_iff_eq] at check
  have tail := check.resolve_left H.off
  have room : 1*2^(4*42)∣2^j := by rw [one_mul];exact pow_dvd_pow _ (by have := H.room;omega)
  exact dill_tail H.main tail room H.legal (by have := H.odd;omega)

theorem freesia_false (H : FreesiaData d j v q r) : False := by
  rcases lt_or_ge v 29 with lt|ge
  · exact freesia_finite H lt
  exact freesia_long H ge

#print axioms freesia_table
#print axioms freesia_finite
#print axioms freesia_false

end FiveSeedForest
