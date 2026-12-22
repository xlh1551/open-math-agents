import IrisDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_early (large : 65536≤e) (width : u^2≤3*e+9*u) : 146*u<e := by
  by_contra! no
  have pos : 0<u := by omega
  have lim : u*u≤447*u := by rw [←sq];omega
  have := Nat.le_of_mul_le_mul_right lim pos
  omega

theorem iris_factor (large : 19≤s) : 149410*(s-12)≤2*2^s := by
  induction s,large using Nat.le_induction with
  | base => decide
  | succ s high ih => rw [pow_succ];omega

theorem iris_late (large : 524288≤e) (width : 2*u^2<(3*e+u)*g)
    (cap : g≤Nat.log 2 e-12) : 223*u<e := by
  have high : 19≤Nat.log 2 e :=
    (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : e≠0)).mpr large
  have fact := iris_factor high
  have lg := Nat.pow_log_le_self 2 (show e≠0 by omega)
  by_contra! no
  have pos : 0<u := by omega
  have lim : 2*u*u<670*g*u := by
    have step := width.trans_le (Nat.mul_le_mul_right g (show 3*e+u≤670*u by omega))
    nlinarith only [step]
  have := lt_of_mul_lt_mul_right lim (Nat.zero_le u)
  omega

theorem iris_upper (near : 104*u<e) (high : 3≤g) (lim : u≤g+2) :
    2*u^2<(3*e+u)*g := by
  have bd : u≤2*g := by omega
  nlinarith only [Nat.mul_le_mul_left u bd,Nat.mul_lt_mul_of_pos_right
    (by omega : 4*u<3*e+u) (by omega : 0<g)]

#print axioms iris_early
#print axioms iris_factor
#print axioms iris_late
#print axioms iris_upper

end FiveSeedForest
