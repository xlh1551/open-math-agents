import RhubarbWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rh_below (D : Waterlily d j h m q) (wm : m=w+2)
    (lt : 4*q<9*2^w) : 16*q≤25*2^w := by
  by_contra! no
  have read := D.read 2 5 (by omega) (by rw [show m-2=w by omega];omega)
    (by rw [show m-2=w by omega];omega)
  have phase := waterlily_phase D 2
  rw [←read,Nat.ModEq] at phase
  have hit := waterlily_even D.legal (i:=j-h-2) rfl (by omega)
  omega

variable {W : ℕ}

theorem rh_far (wp : 8≤W) (small : 16*q≤25*W) :
    36*W<(elmDistance (4*q) (9*W))^2 := by
  have gap : 11*W≤4*elmDistance (4*q) (9*W) := by unfold elmDistance;omega
  nlinarith only [Nat.pow_le_pow_left gap 2,Nat.mul_le_mul_right W wp,wp]

theorem rh_above (sc : 4*U=9*W) (hi : U<q)
    (le : 2*(q+U)≤4*(elmDistance q U)^2) :
    36*W<(elmDistance (4*q) (9*W))^2 := by
  have eq : elmDistance (4*q) (9*W)=4*elmDistance q U := by unfold elmDistance;omega
  rw [eq]
  nlinarith only [sc,hi,le]

#print axioms rh_below
#print axioms rh_far
#print axioms rh_above

end FiveSeedForest
