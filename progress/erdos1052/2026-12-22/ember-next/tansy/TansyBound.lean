import TansySquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tansy_coeff_pos (p : ℕ) : 0<tansyCoeff p := by
  unfold tansyCoeff tansySlope
  positivity

theorem tansy_bound (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) :
    2*e<tansyCoeff p*(e+4-4*F.cost m) := by
  let G := e+4-4*F.cost m
  let W := max (10*tansyLift p) (G+8)
  have gp : 3≤G := by
    have := fern_forest F mm least odd dvd
    unfold G
    omega
  have kp : 0<tansySlope p := Nat.succ_pos _
  have first : 10*tansyLift p≤W := le_max_left _ _
  have second : e+4-4*F.cost m+8≤W := le_max_right _ _
  obtain ⟨sw,le⟩ := tansy_gap low gp
  rcases tansy_side F mm least prime odd dvd low dv sw second with near|⟨lo,gt,cap⟩
  · exact tansy_small kp (show 0<G by omega) (tansy_absorb first near) le
  exact tansy_square kp (tansy_absorb (first.trans gt.le) cap)
    (iris_narrow F mm least prime odd dvd lo)

theorem tansy_linear (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) :
    4*tansyCoeff p*F.cost m+2*e<tansyCoeff p*(e+4) := by
  have step := tansy_bound F mm least prime odd dvd low dv
  rw [Nat.mul_sub,←mul_assoc,mul_comm (tansyCoeff p) 4] at step
  omega

theorem tansy_target (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e)
    (small : tansyCoeff p*(Nat.log 2 e-12)≤2*e) :
    4*F.cost m+Nat.log 2 e≤e+15 := by
  by_contra! no
  have less := tansy_bound F mm least prime odd dvd low dv
  exact less.not_ge ((Nat.mul_le_mul_left (tansyCoeff p)
    (show e+4-4*F.cost m≤Nat.log 2 e-12 by omega)).trans small)

#print axioms tansy_coeff_pos
#print axioms tansy_bound
#print axioms tansy_linear
#print axioms tansy_target

end FiveSeedForest
