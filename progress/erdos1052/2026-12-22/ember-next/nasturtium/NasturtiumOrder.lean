import NasturtiumScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nast_neg (inv : q*d ≡ 1 [MOD 2^u]) (le : w≤u) :
    2^w∣d+A ↔ 2^w∣A*q+1 := by
  have md := inv.of_dvd (pow_dvd_pow _ le)
  rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
  constructor
  · intro dv
    have hit := dv.mul_left q
    rw [mul_add,mul_zero,mul_comm q A,add_comm] at hit
    exact (md.symm.add_left _).trans hit
  intro dv
  have hit := dv.mul_right d
  rw [add_mul,zero_mul,mul_assoc,one_mul,add_comm] at hit
  have close := md.symm.mul_left A
  rw [mul_one] at close
  exact (close.add_left _).trans hit

theorem nast_order (H : Sweetpea e d j h u g m q) (dv : 2^w∣d+A) (size : A≤2^p)
    (early : 2*w<u) (deep : 3*p+2*m<3*w) :
    ∃ n a, w≤n ∧ Odd a ∧ A*q+1=a*2^n ∧ 2*n<u := by
  have inv := iris_inverse H.lower
  have low := (nast_neg inv (by omega : w≤u)).mp dv
  obtain ⟨n,a,oa,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show A*q+1≠0 by omega)
  have le : w≤n := by
    by_contra! lt
    have hit := (pow_dvd_pow 2 (show n+1≤w by omega)).trans low
    rw [pow_succ,eq] at hit
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^n) hit
    have := Nat.odd_iff.mp oa
    omega
  refine ⟨n,a,le,oa,eq.trans (mul_comm _ _),?_⟩
  by_contra! large
  have odd := Nat.odd_iff.mp H.odd
  have scale := H.scale
  have gap := H.gap
  have high : 2^(u/2+1)∣d+A := by
    apply (nast_neg inv (by omega : u/2+1≤u)).mpr
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have := (sweetpea_bound H (by omega) (by omega) high size).1
  omega

#print axioms nast_neg
#print axioms nast_order

end FiveSeedForest
