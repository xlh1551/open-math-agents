import ZiziaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem zizia_sum (exp : D+B+B^2 ≡ V*t+B*V*t [MOD G*16])
    (high : Y+1+V*t ≡ 0 [MOD G*16]) (shape : t+1=R*c) (rem : c ≡ 1 [MOD 16])
    (bg : G=B*V*R) (bj : J=B*V+B+1) (bk : B=V*R*K) :
    D+Y+J+G*K ≡ G [MOD G*16] := by
  have power : G*K=B^2 := by rw [bg,bk];ring
  have cut : B*V+B*V*t ≡ G [MOD G*16] := by
    rw [show B*V+B*V*t=G*c by rw [bg,mul_assoc (B*V),←shape];ring]
    simpa using rem.mul_left' G
  calc
    _ = D+B+B^2+(Y+1+B*V) := by rw [power,bj];ring
    _ ≡ V*t+B*V*t+(Y+1+B*V) [MOD G*16] := exp.add_right _
    _ = Y+1+V*t+(B*V+B*V*t) := by ring
    _ ≡ 0+G [MOD G*16] := high.add cut
    _ = G := zero_add _

theorem zizia_tail (iv : Ivy Y) (vp : 0<V) (rp : 1<R) (cut : V*R=2^(i+1))
    (co : c%2=1) (sum : Y+1+V*R*c=V*R*(16*a)+V) : c ≡ 1 [MOD 16] := by
  have gp := Nat.mul_pos vp (show 0<R by omega)
  have small : V-1<V*R := by have := Nat.le_mul_of_pos_right V (show 0<R by omega);omega
  have div : Y+V*R*c=V-1+V*R*(16*a) := by omega
  have read := congrArg (· / (V*R)) div
  simp only [Nat.add_mul_div_left _ _ gp,Nat.div_eq_of_lt small,zero_add] at read
  have odd : Y/(V*R)%2=1 := by omega
  have legal : Ivy (Y/(V*R)) := by
    apply lantana_cut iv (i:=i)
    rw [cut,pow_succ,←Nat.div_div_eq_div_mul] at odd ⊢
    have left : Y/2^i+2*c=(V-1)/2^i+2*(16*a) := by
      have pos : 0<2^i := by positivity
      have eq := congrArg (· / 2^i) div
      rw [cut,pow_succ,mul_assoc,mul_assoc (2^i) 2 (16*a),
        Nat.add_mul_div_left _ _ pos,Nat.add_mul_div_left _ _ pos] at eq
      exact eq
    have sm : V≤2^i := by rw [pow_succ] at cut;nlinarith only [cut,Nat.mul_le_mul_left V (show 2≤R by omega)]
    rw [Nat.div_eq_of_lt (by omega : V-1<2^i)] at left
    omega
  have := yam_odd legal odd
  rw [Nat.ModEq]
  omega

#print axioms zizia_sum
#print axioms zizia_tail

end FiveSeedForest
