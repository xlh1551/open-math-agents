import HibiscusClose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_once (qp : 0<q) (low : 7≤D) (res : D%8=7)
    (eq : 2^u*D^2+(q*D+1)=2^j*q) (disc : q^2≤4*2^u) (floor : 2*2^u<q^2)
    (ju : u≤j) (large : 15≤u) (near : 2*(j-u)≤u) : False := by
  have dv : 2^u∣q*D+1 := by
    apply (Nat.dvd_add_right (dvd_mul_right (2^u) (D^2))).mp
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ju) _
  obtain ⟨Y,yn⟩ := dv
  have link : D^2+Y=q*2^(j-u) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^u)
    rw [mul_add,←yn,eq,mul_left_comm,←pow_add,Nat.add_sub_of_le ju,mul_comm]
  apply hibiscus_close qp low res (Nat.pow_le_pow_right (by decide : 0<2) large)
    disc floor link yn
  rw [←pow_mul,mul_comm (j-u)]
  exact Nat.pow_le_pow_right (by decide) near

#print axioms hibiscus_once

end FiveSeedForest
