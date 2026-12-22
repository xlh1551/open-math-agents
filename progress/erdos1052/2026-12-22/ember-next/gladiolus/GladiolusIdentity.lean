import GladiolusLength

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glad_identity (H : Sweetpea e d j h u g m q)
    (le : w≤j) (val : d=1+z) :
    d*(d+q) ≡ d*(2+2^u)+(z^2+2^u*(d*z)) [MOD 2^w] := by
  rw [mul_add,←sq]
  have aux := (H.lower.main.of_dvd (pow_dvd_pow 2 le)).symm.add_left (d^2)
  convert aux using 1
  rw [val];ring

theorem glad_divides (H : Sweetpea e d j h u g m q)
    (hit : 2^n∣d-1) (le : w≤n+min n u) (room : w≤j) (val : q=2^u+2+a) :
    2^w∣d+a := by
  let z := d-1
  have line : d=1+z := by unfold z;have := H.lower.big;omega
  have left : 2^w∣z^2 := by
    have dvd := pow_dvd_pow_of_dvd hit 2
    rw [←pow_mul] at dvd
    exact (pow_dvd_pow 2 (by omega : w≤n*2)).trans dvd
  have right : 2^w∣2^u*(d*z) := by
    apply dvd_trans (pow_dvd_pow 2 (show w≤u+n by omega))
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hit _)
  have eq := glad_identity H room line
  have od : Odd d := Nat.odd_iff.mpr (by have := H.eight;omega)
  have goal : d*(d+a) ≡ 0 [MOD 2^w] := by
    apply Nat.ModEq.add_left_cancel' (d*(2+2^u))
    rw [show d*(2+2^u)+d*(d+a)=d*(d+q) by rw [val];ring]
    exact eq.trans ((Nat.modEq_zero_iff_dvd.mpr (dvd_add left right)).add_left _)
  exact ((Nat.coprime_two_right.mpr od).symm.pow_left w).dvd_of_dvd_mul_left
    (Nat.modEq_zero_iff_dvd.mp goal)

theorem glad_positive (H : Sweetpea e d j h u g m q) (oh : h%2=1)
    (band : LantanaBand d j (j-h) (2^j-d) (m-2) q)
    (gt : 2^u+1<q) (room : m≤j) (hit : 2^n∣d-1) : n+min n u<m := by
  by_contra! ge
  let a := q-2^u-2
  have val : q=2^u+2+a := by unfold a;omega
  have dv := glad_divides H hit ge room val
  obtain ⟨L,Y,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show d+a≠0 by have := H.lower.big;omega)
  have low := glad_high H oh band gt val eq odd
  have step := (pow_dvd_pow 2 (show L+1≤m by omega)).trans dv
  rw [eq,pow_succ] at step
  have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^L) step
  have := Nat.odd_iff.mp odd
  omega

#print axioms glad_identity
#print axioms glad_divides
#print axioms glad_positive

end FiveSeedForest
