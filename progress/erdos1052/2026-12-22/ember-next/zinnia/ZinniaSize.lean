import ZinniaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zinnia_size (small : 2*q≤2^u) (low : 9≤u) :
    2*(q^2+4*2^u)≤2^(2*u) ∧ (q^2+4*2^u)*q*2^w≤2^(w+3*u-2) := by
  have t := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤u by omega)
  have le : 2*(q^2+4*2^u)≤2^(2*u) := by
    rw [mul_comm 2 u,pow_mul]
    nlinarith only [Nat.pow_le_pow_left small 2,Nat.mul_le_mul_right (2^u) t]
  refine ⟨le,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2^2)
  calc
    _ = 2*(q^2+4*2^u)*(2*q)*2^w := by ring
    _ ≤ 2^(2*u)*2^u*2^w := Nat.mul_le_mul_right _ (Nat.mul_le_mul le small)
    _ = _ := by rw [←pow_add,←pow_add,←pow_add];congr 1;omega

theorem zinnia_sum (le : 2^(i+1)≤2^a+2^b) : i≤max a b := by
  have ea := Nat.pow_le_pow_right (by decide : 0<2) (le_max_left a b)
  have eb := Nat.pow_le_pow_right (by decide : 0<2) (le_max_right a b)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_succ] at le
  omega

theorem zinnia_diff_bound (H : Zinnia u i w q C X y z)
    (hy : y≤2^Y) (hz : z≤2^V) (ne : y^2+q^2*z≠4*2^u*z) :
    min i w≤max (2*Y) (2*u+V)+1 ∧
      i≤max (max (2*Y) (2*u+V)+1) (w+3*u-2) := by
  obtain ⟨le,last⟩ := zinnia_size (w:=w) H.small H.big
  let m := max (2*Y) (2*u+V)
  have bound : y^2+(q^2+4*2^u)*z≤2^(m+1) := by
    have ly : y^2≤2^m := by
      have t := Nat.pow_le_pow_left hy 2
      rw [←pow_mul,mul_comm Y] at t
      exact t.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left _ _))
    have lz : (q^2+4*2^u)*z≤2^m := by
      have t := Nat.mul_le_mul (show q^2+4*2^u≤2^(2*u) by omega) hz
      rw [←pow_add] at t
      exact t.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right _ _))
    rw [pow_succ 2 m]
    omega
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((zinnia_primary H ne).trans bound),?_⟩
  apply zinnia_sum
  apply (zinnia_secondary H).trans
  rw [add_mul] at bound
  change _ ≤ 2^(m+1)+_
  omega

theorem zinnia_same_bound (H : Zinnia u i w q C X y z)
    (hy : y≤2^Y) (hz : z≤2^V) (same : y^2+q^2*z=4*2^u*z) :
    i≤max (Y+V) (2*u)+3 := by
  have t := Nat.mul_le_mul hy hz
  rw [←pow_add] at t
  have l := t.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left (Y+V) (2*u)))
  have r := Nat.mul_le_mul_left (2^u) H.small
  rw [←pow_add,←two_mul] at r
  have p := r.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (Y+V) (2*u)))
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  apply (zinnia_equal H same).trans
  rw [pow_add _ _ 3]
  nlinarith only [l,p,Nat.zero_le (2^max (Y+V) (2*u))]

#print axioms zinnia_size
#print axioms zinnia_sum
#print axioms zinnia_diff_bound
#print axioms zinnia_same_bound

end FiveSeedForest
