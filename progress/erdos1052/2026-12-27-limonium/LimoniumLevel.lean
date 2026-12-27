import LimoniumFiber
import LimoniumWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

noncomputable def lmnRow (R u L A : ℕ) : Finset ℕ :=
  lmnFiber R u L (3*(A+1)) (15*(A+1)) (2^((u+3)/2)*(A+1)+1) ∪
   (lmnFiber R u L (2^((u+3)/2)*(A+1)+1) (15*(A+1)) (3*(A+1)) ∪
    lmnFiber R u L 0 15 (A+2^((u+3)/2)))

noncomputable def lmnLevel (R i : ℕ) : Finset ℕ :=
  let u := 23+2*i
  if u≤R then (lmnWords (u-3)).biUnion fun x => lmnRow R u (i+2) (8*x) else ∅

theorem lmn_row_card (lu : L≤u) (ur : u≤R) (x : ℕ) :
    (lmnRow R u L (8*x)).card≤3*2^(R-u+L-1) := by
  have odd : Odd (15*(8*x+1)) := Nat.odd_iff.mpr (by omega)
  unfold lmnRow
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (lmn_fiber_card lu ur odd _ _) ((card_union_le _ _).trans
    (Nat.add_le_add (lmn_fiber_card lu ur odd _ _)
      (lmn_fiber_card lu ur (by decide : Odd (15:ℕ)) _ _)))).trans
  omega

theorem lmn_level_card (R i : ℕ) (le : 23+2*i≤R) :
    (lmnLevel R i).card≤3*lmnCount (2*i+20)*2^(R-(23+2*i)+i+1) := by
  simp only [lmnLevel,if_pos le]
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=lmnWords (23+2*i-3))
    (fun x _ => lmn_row_card (show i+2≤23+2*i by omega) le x)).trans
  rw [sum_const,smul_eq_mul,show 23+2*i-3=2*i+20 by omega,
    show R-(23+2*i)+(i+2)-1=R-(23+2*i)+i+1 by omega]
  apply (Nat.mul_le_mul_right _ (lmn_words_card _)).trans
  exact le_of_eq (by ring)

theorem lmn_level_empty (R i : ℕ) (lt : R<23+2*i) : lmnLevel R i=∅ := by
  simp only [lmnLevel,if_neg lt.not_ge]

theorem lmn_level_mem (eq : u=23+2*i) (le : u≤R) (legal : Ivy (d-1))
    (eight : d%8=1) (row : r∈lmnRow R u (i+2) ((d-1)%2^u)) : r∈lmnLevel R i := by
  obtain ⟨x,mem,hit⟩ := lmn_word legal eight (show 3≤u by omega)
  simp only [lmnLevel,←eq,if_pos le]
  exact mem_biUnion.mpr ⟨x,mem,by rwa [←hit]⟩

#print axioms lmn_row_card
#print axioms lmn_level_card
#print axioms lmn_level_empty
#print axioms lmn_level_mem

end FiveSeedForest
