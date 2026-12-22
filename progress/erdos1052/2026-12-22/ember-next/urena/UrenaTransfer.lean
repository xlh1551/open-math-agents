import UrenaTop

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P W : ℕ}

theorem urena_pair (_lo : Y≤Z) (short : B*(Z-Y)≤X) (size : 2*(Z+Y)≤s*R*X) :
    2*B*Z^2≤2*B*Y^2+s*R*X^2 := by
  have val : B*Z≤X+B*Y := by
    rw [Nat.mul_sub] at short
    omega
  have a := Nat.mul_le_mul_right (Z+Y) val
  nlinarith only [a,Nat.mul_le_mul_right X size]

theorem urena_transfer (H : Urena D X w q P M E) (rp : 0<R)
    (diff : U+z=C*q) (sc : R^2*U=C*A^2*2^w)
    (band : 2*B*(R*D)^2≤2*B*(A*X)^2+s*R*X^2) (cut : 2*C*R*B≤2^(w+6)) :
    2*R*B*z≤s*C*2^w := by
  have err := (Nat.mul_le_mul_right E cut).trans_lt H.tiny
  have ax := congrArg (fun x : ℕ => (2*B*C*A^2+s*R*C)*x) H.ax
  have id := congrArg (fun x : ℕ => 2*B*C*R^2*x) H.id
  have lim := Nat.mul_le_mul_left (C*M) band
  have link := congrArg (fun x : ℕ => 2*B*P*x) sc
  have tot := congrArg (fun x : ℕ => 2*B*P*R^2*x) diff
  have step : 2*R*B*z*(P*R)≤s*C*2^w*(P*R)+(2*C*R*B*E)*R := by
    nlinarith only [ax,id,lim,link,tot]
  by_contra! no
  have high := Nat.mul_le_mul_right (P*R) (show s*C*2^w+1≤2*R*B*z by omega)
  nlinarith only [high,step,Nat.mul_lt_mul_of_pos_right err rp]

theorem urena_close (H : Urena D X w q P M E) (rp : 0<R)
    (cp : 0<C) (sc : R^2*U=C*A^2*2^w) (lo : A*X≤R*D) :
    U<C*q := by
  have less := Nat.mul_lt_mul_of_pos_left (urena_above H rp lo) cp
  apply Nat.lt_of_mul_lt_mul_left (a:=R^2)
  nlinarith only [sc,less]

#print axioms urena_pair
#print axioms urena_transfer
#print axioms urena_close

end FiveSeedForest
