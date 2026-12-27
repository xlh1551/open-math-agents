import SolidagoGrowth
import SolidagoMagnitude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sld_coeff (de : D=2^A) (ka : K≤A) (md : m≤D) (gd : g≤D)
    (zm : Z≤m) (ct : C*T^2≤2^(A+K)) (td : T≤D) (hd : H≤2^K)
    (mag : max a b<Z*2^K) : (sldL m g C H T a b).natAbs≤6*D^3 := by
  have kd : 2^K≤D := by rw [de];exact Nat.pow_le_pow_right (by decide) ka
  have ind (l : ℕ) (le : l≤max a b) : 4*g*l≤4*D^3 := by
    have hi := le.trans (mag.le.trans (Nat.mul_le_mul (zm.trans md) kd))
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 gd) hi).trans
    exact le_of_eq (by ring)
  have d2 : 2^(A+K)≤D*D := by rw [pow_add];exact Nat.mul_le_mul de.ge kd
  have mc : m*C*T^2≤D^3 := by
    rw [mul_assoc]
    apply (Nat.mul_le_mul md (ct.trans d2)).trans
    exact le_of_eq (by ring)
  have mh : m*H*T≤D^3 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul md (hd.trans kd)) td).trans
    exact le_of_eq (by ring)
  have := ind a (le_max_left _ _)
  have := ind b (le_max_right _ _)
  unfold sldL
  omega

theorem sld_size (base : 7≤A) (ka : K≤A) (ml : 3≤m) (md : m≤2^A)
    (gd : g≤2^A) (zm : Z≤m) (ct : C*T^2≤2^(A+K)) (tp : 4≤T) (td : T≤2^A)
    (hd : H≤2^K) (mag : max a b<Z*2^K) : sldDelta m g C H T a b<2^(5*m*A) := by
  let D := 2^A
  have dp : 0<D := by unfold D;positivity
  have kd : 2^K≤D := Nat.pow_le_pow_right (by decide) ka
  have pt : 0<T := by omega
  have cd : C≤D*D := by
    apply (Nat.le_mul_of_pos_right C (show 0<T^2 by positivity)).trans
    apply ct.trans
    rw [pow_add]
    exact Nat.mul_le_mul (le_refl _) kd
  have jw : ((m*C:ℕ):ℤ).natAbs≤D^3 := by
    rw [Int.natAbs_natCast]
    apply (Nat.mul_le_mul md cd).trans
    change D*(D*D)≤D^3
    exact le_of_eq (by ring)
  have ww : ((m*H:ℕ):ℤ).natAbs≤D^3 := by
    rw [Int.natAbs_natCast]
    apply (Nat.mul_le_mul md (hd.trans kd)).trans
    change D*D≤D^3
    rw [←pow_two]
    exact Nat.pow_le_pow_right dp (by decide)
  have lw := sld_coeff rfl ka md gd zm ct td hd mag
  exact lt_of_le_of_lt (sld_growth m dp td jw ww lw) (sld_power base ml)

#print axioms sld_coeff
#print axioms sld_size

end FiveSeedForest
