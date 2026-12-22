import HibiscusCube

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_distinct {K L P Q W : ℕ} (pp : 1<P) (qp : 0<Q)
    (kp : 0<K)
    (hw : K^3*L+1=P*W) (cube : W+3*P*L^2+K^4*Q=3*L+P^2*L^3) :
    W≠3*L := by
  intro no
  rw [no,←mul_assoc] at hw
  have dv : L∣1 := by
    apply (Nat.dvd_add_right (dvd_mul_left L (K^3))).mp
    rw [hw]
    exact dvd_mul_left _ _
  have el : L=1 := Nat.eq_one_of_dvd_one dv
  rw [no,el] at cube
  rw [el,mul_one,mul_one] at hw
  norm_num at cube
  have eq : K^4*Q+3*P=P^2 := by omega
  have cop : Nat.Coprime P K := by
    have dk : P.gcd K∣K^3 := dvd_pow (Nat.gcd_dvd_right _ _) (by decide)
    have dp := dvd_mul_of_dvd_left (Nat.gcd_dvd_left P K) 3
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right dk).mp (by rw [hw];exact dp))
  have pq : P∣Q := by
    apply (cop.pow_right 4).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (dvd_mul_left P 3)).mp
    rw [eq]
    exact dvd_pow_self _ (by decide)
  have cmp : P≤K^4 := by
    exact (show P≤K^3 by omega).trans (Nat.pow_le_pow_right kp (by decide))
  have := Nat.mul_le_mul cmp (Nat.le_of_dvd qp pq)
  rw [sq] at eq
  omega

#print axioms hibiscus_distinct

end FiveSeedForest
