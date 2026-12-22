import IrisObstruction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_norm_bound (S : IrisTerminal u q m a b t) (mu : 2*m≤u) :
    2^u*a^2≤q*(2^m*t)*2^m := by
  have base : 2^(u-2*m)*a^2≤q*t := by rw [S.norm];omega
  have pow : 2^u=2^(u-2*m)*(2^m)^2 := by
    rw [←pow_mul,←pow_add,show u-2*m+m*2=u by omega]
  rw [pow]
  nlinarith only [Nat.mul_le_mul_right ((2^m)^2) base]

theorem iris_cube (S : IrisTerminal u q m a b t)
    (legal : Ivy (d-1)) (dp : 0<d) (oq : Odd q)
    (inv : q*d ≡ 1 [MOD 2^u]) (far : 3*m+3≤u)
    (size : 2^m*t≤H) (large : 16≤H) :
    (2^u)^2≤q^2*H^3 := by
  have le := iris_norm_bound S (by omega)
  have one : 1≤a^2 := Nat.one_le_pow _ _ S.ap
  have low : 2^u≤q*H*2^m := by
    apply le_trans _ (Nat.mul_le_mul_right (2^m) (Nat.mul_le_mul_left q size))
    exact (Nat.le_mul_of_pos_right _ one).trans le
  by_cases small : m≤2
  · have aux : (2^m)^2≤H := by
      rw [←pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0<2) (show m*2≤4 by omega)).trans large
    apply (Nat.pow_le_pow_left low 2).trans
    rw [mul_pow,mul_pow]
    exact (Nat.mul_le_mul_left _ aux).trans_eq (by ring)
  have obs := iris_obstruction S legal dp oq inv (by omega) far
  have high : 2^u*2^m≤q*H^2 := by
    apply (Nat.mul_le_mul_left (2^u) obs.le).trans
    apply le_trans _ (Nat.mul_le_mul_left q (Nat.pow_le_pow_left size 2))
    nlinarith only [Nat.mul_le_mul_right t le]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^m)
  nlinarith only [Nat.mul_le_mul low high]

#print axioms iris_norm_bound
#print axioms iris_cube

end FiveSeedForest
