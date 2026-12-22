import QuinoaEndpoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_state (dp : 0<d) (gt : 1<Q) (hit : Q*d ≡ 1 [MOD 2^w])
    (endpt : i+m≤w) :
    ∃ a z : ℕ, Q*a=2^i*z+1 ∧ z<Q ∧ 2^m∣Q*((d-1)/2^i)+z := by
  let a := (d-1)%2^i+1
  let x := (d-1)/2^i
  have pos : 0<2^i := by positivity
  have low : a≤2^i := Nat.mod_lt _ pos
  have eq : d=2^i*x+a := by
    have := Nat.div_add_mod (d-1) (2^i)
    unfold x a
    omega
  have ap : 1≤Q*a := Nat.mul_pos (by omega) (by unfold a;omega)
  have dec : Q*d=2^i*(Q*x)+Q*a := by rw [eq,mul_add,mul_left_comm]
  have dv := hit.of_dvd (pow_dvd_pow 2 endpt)
  rw [pow_add,dec] at dv
  have aux := dv.of_dvd (dvd_mul_right _ _)
  have md : Q*a ≡ 1 [MOD 2^i] := by
    exact (Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)).symm.trans aux
  obtain ⟨z,link⟩ := (Nat.modEq_iff_dvd' ap).mp md.symm
  have ax : Q*a=2^i*z+1 := by omega
  refine ⟨a,z,ax,?_,?_⟩
  · by_contra! no
    have lower := Nat.mul_le_mul_left (2^i) no
    have upper := Nat.mul_le_mul_left Q low
    rw [mul_comm _ Q] at lower
    omega
  rw [ax,←add_assoc,←mul_add] at dv
  exact Nat.dvd_of_mul_dvd_mul_left pos (Nat.add_modEq_right_iff.mp dv)

theorem rue_repeat (a1 : Q*a=2^i*z+1) (a2 : Q*b=2^j*z+1)
    (lt : i<j) : Q∣2^(j-i)-1 := by
  have link : 2^(j-i)*(Q*a)+1=Q*b+2^(j-i) := by
    rw [a1,mul_add,mul_one,←mul_assoc,←pow_add,Nat.sub_add_cancel lt.le,a2]
    omega
  rw [mul_left_comm] at link
  have both := Nat.dvd_sub (dvd_mul_right Q (2^(j-i)*a)) (dvd_mul_right Q b)
  rwa [show Q*(2^(j-i)*a)-Q*b=2^(j-i)-1 by omega] at both

#print axioms rue_state
#print axioms rue_repeat

end FiveSeedForest
