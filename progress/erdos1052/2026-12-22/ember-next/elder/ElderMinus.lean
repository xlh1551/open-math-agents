import ElderLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem elder_minus (H : ElderData e d j u t q)
    (P : ElderShape u j x y b S R B C) (eq : q+4*b*R=B+1+(2*b*R)^2) : False := by
  obtain ⟨rb,_,ds,_⟩ := elder_small_R P
  have cap := P.cap
  have odd := P.orr
  have rp : 0<R := by omega
  let a := b-R
  let N := S-(3*R^2+1)
  let U := b*R^2-R
  let Z := a+b*N
  let E := 1+4*b*U+C*Z
  have ar : a+R=b := by unfold a;omega
  have ns : N+3*R^2+1=S := by
    have : 1≤R^2 := by nlinarith
    unfold N;omega
  have ur : U+R=b*R^2 := by
    have := Nat.le_mul_of_pos_right b (by positivity : 0<R^2)
    unfold U;omega
  have zr : Z+R+3*b*R^2=B := by
    unfold Z
    rw [P.full]
    nlinarith only [ar,congrArg (fun t : ℕ => b*t) ns]
  have form : q=B+1+4*b*U := by
    nlinarith only [eq,congrArg (fun t : ℕ => 4*b*t) ur]
  have pw : C*(2*B)=2^(3+x+u+u) := by
    rw [elder_cpow P,P.value,←pow_succ',←pow_add]
    congr 1;omega
  have lift := elder_lift P ur zr (show E=1+4*b*U+C*Z from rfl)
  have hit := elder_hit H P form rfl lift pw P.wide (by omega)
  have rem : d-1 ≡ 4*b*U+C*(a+b*N) [MOD 2*C*(b*S)] := by
    rw [←P.full,show 2*C*B=C*(2*B) by ring,pw]
    apply Nat.ModEq.add_left_cancel' 1
    rw [Nat.add_sub_of_le (by have := H.odd;omega : 1≤d),←add_assoc]
    exact hit
  have lo : 2*(4*b*U)<C := by
    have bound := Nat.mul_lt_mul_of_pos_left (show 2*R^2<S by omega)
      (show 0<b by omega)
    have step : 2*U<B := by rw [P.full];nlinarith only [bound,ur,Nat.zero_le R]
    rw [P.scale,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left step (by omega)
  have ev : N%2=0 := by
    have : R^2%2=1 := by rw [sq,Nat.mul_mod,odd]
    omega
  obtain ⟨ma,mn⟩ := elder_unpack H.legal (elder_cpow P |>.trans
    (show 2^(2+x+u)=2^(1+x+u+1) by congr 1;omega)) P.base P.side lo
    (show a<b by omega) (show N<S by omega) ev rem
  exact elder_cycle P.base P.side (by rw [P.sum];exact P.ou) ar ns ma mn

#print axioms elder_minus

end FiveSeedForest
