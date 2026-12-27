import MahoniaPrior

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

noncomputable def mhnRow (R u L A : ℕ) : Finset ℕ :=
  lmnFiber R R L ((2^u+3)*(A+1)) (15*(A+1)) (2^((u+3)/2)*(A+1)+(2^u*(A+1)^2+1)) ∪
   (lmnFiber R R L (2^((u+3)/2)*(A+1)+(2^u*(A+1)^2+1)) (15*(A+1)) ((2^u+3)*(A+1)) ∪
    lmnFiber R R L ((1+3*2^u)*(A+1)) (15*(A+1)) (2^((u+3)/2)*(A+1)+((A+1)^2+2^u)))

noncomputable def mhnLevel (R i : ℕ) : Finset ℕ :=
  ((mhnPrior_quillAll R).filter fun A => Odd (A+1)).biUnion fun A => mhnRow R (23+2*i) (i+2) A

theorem mhn_row_card (le : i+2≤R) (odd : Odd (A+1)) (u : ℕ) :
    (mhnRow R u (i+2) A).card≤3*2^(i+1) := by
  have h : Odd (15*(A+1)) := (by decide : Odd (15:ℕ)).mul odd
  have bd (X Y : ℕ) : (lmnFiber R R (i+2) X (15*(A+1)) Y).card≤2^(i+1) := by
    have b := lmn_fiber_card le (le_refl R) h X Y
    rw [show R-R+(i+2)-1=i+1 by omega] at b
    exact b
  unfold mhnRow
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (bd _ _) ((card_union_le _ _).trans
    (Nat.add_le_add (bd _ _) (bd _ _)))).trans
  omega

theorem mhn_level_card (le : i+2≤R) :
    (mhnLevel R i).card ≤ 3*(mhnPrior_quillAll R).card*2^(i+1) := by
  unfold mhnLevel
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=(mhnPrior_quillAll R).filter fun A => Odd (A+1))
    (fun A ha => mhn_row_card le (mem_filter.mp ha).2 (23+2*i))).trans
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans (le_of_eq (by ring))

noncomputable def mhnPrefix (R : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => mhnPrefix R k ∪ mhnLevel R k

theorem mhn_prefix_mem (lt : i < k) (hit : r∈mhnLevel R i) : r∈mhnPrefix R k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [mhnPrefix]
    by_cases eq : i=k
    · subst i
      exact mem_union_right _ hit
    exact mem_union_left _ (ih (by omega))

theorem mhn_prefix_card (le : k+1≤R) :
    (mhnPrefix R k).card ≤ 6*(mhnPrior_quillAll R).card*2^k := by
  induction k with
  | zero => simp [mhnPrefix]
  | succ k ih =>
    rw [mhnPrefix]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (ih (by omega)) (mhn_level_card (by omega : k+2≤R))).trans
    exact le_of_eq (by ring)

#print axioms mhn_row_card
#print axioms mhn_level_card
#print axioms mhn_prefix_mem
#print axioms mhn_prefix_card

end FiveSeedForest
