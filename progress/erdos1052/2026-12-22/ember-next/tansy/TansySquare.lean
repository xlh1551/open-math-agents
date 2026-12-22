import TansyForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def tansySlope (p : ℕ) : ℕ := 4*tansyLift p+1

def tansyCoeff (p : ℕ) : ℕ := tansySlope p*(3*tansySlope p+1)

theorem tansy_absorb (wbig : 10*tansyLift p≤w)
    (cap : e≤(10+4*w)*tansyLift p) : e≤tansySlope p*w := by
  unfold tansySlope
  rw [add_mul,one_mul]
  rw [add_mul,mul_right_comm 4] at cap
  omega

theorem tansy_gap (low : 3≤p) (gp : 3≤G) :
    let W := max (10*tansyLift p) (G+8)
    Nat.log 2 p≤W ∧ W≤tansySlope p*G := by
  intro W
  obtain ⟨le,large⟩ := tansy_lift_low low
  have lg : Nat.log 2 p≤p := Nat.log_le_self _ _
  have a := Nat.mul_le_mul_left (tansySlope p) gp
  have b := Nat.mul_le_mul_right G (show 4≤tansySlope p by unfold tansySlope;omega)
  unfold W
  unfold tansySlope at *
  omega

theorem tansy_small (kp : 0<k) (gp : 0<G) (cap : e≤k*w) (le : w≤k*G) :
    2*e<k*(3*k+1)*G := by
  have step := cap.trans (Nat.mul_le_mul_left _ le)
  calc
    _ ≤ 2*(k*(k*G)) := Nat.mul_le_mul_left _ step
    _ = k*(2*k)*G := by ring
    _ < k*(3*k+1)*G := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (by omega) kp) gp

theorem tansy_square (kp : 0<k) (cap : e≤k*u) (sq : 2*u^2<(3*e+u)*G) :
    2*e<k*(3*k+1)*G := by
  have first : 2*u<(3*k+1)*G := by
    refine Nat.lt_of_mul_lt_mul_right (show 2*u*u<(3*k+1)*G*u from ?_)
    calc
      _ = 2*u^2 := by ring
      _ < _ := sq
      _ ≤ (3*(k*u)+u)*G := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ 2*(k*u) := Nat.mul_le_mul_left _ cap
    _ = k*(2*u) := by ring
    _ < k*((3*k+1)*G) := Nat.mul_lt_mul_of_pos_left first kp
    _ = _ := by ring

#print axioms tansy_absorb
#print axioms tansy_gap
#print axioms tansy_small
#print axioms tansy_square

end FiveSeedForest
