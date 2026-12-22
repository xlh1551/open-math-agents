import JacarandaPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem jacaranda_state (eight : d%8=1) (large : 2*A<Q)
    (hit : Q*d ≡ A [MOD 2^w]) (endpt : i+m≤w) :
    ∃ a z : ℕ, Q*a=A+2^i*z ∧ 0<z ∧ z≤Q ∧
      2^m∣Q*((d-1)/2^i)+z := by
  let a := (d-1)%2^i+1
  let x := (d-1)/2^i
  have pos : 0<2^i := by positivity
  have low : a≤2^i := Nat.mod_lt _ pos
  have eq : d=2^i*x+a := by
    have := Nat.div_add_mod (d-1) (2^i)
    unfold x a
    omega
  have dec : Q*d=2^i*(Q*x)+Q*a := by
    conv => lhs;rw [eq]
    ring
  have hi : A<Q*a := by
    have := Nat.le_mul_of_pos_right Q (show 0<a by unfold a;omega)
    omega
  have md := hit.of_dvd (pow_dvd_pow 2 endpt)
  rw [pow_add,dec] at md
  have ma := md.of_dvd (dvd_mul_right _ _)
  have id : 2^i*(Q*x)+Q*a ≡ Q*a [MOD 2^i] :=
    Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
  obtain ⟨z,link⟩ := (Nat.modEq_iff_dvd' hi.le).mp (ma.symm.trans id)
  have val : Q*a=A+2^i*z := by omega
  refine ⟨a,z,val,?_,?_,?_⟩
  · by_contra! no
    rw [show z=0 by omega,mul_zero] at val
    omega
  · apply Nat.le_of_mul_le_mul_left _ pos
    have upper := Nat.mul_le_mul_left Q low
    rw [mul_comm Q (2^i)] at upper
    omega
  rw [val,show 2^i*(Q*x)+(A+2^i*z)=2^i*(Q*x+z)+A by ring] at md
  exact Nat.dvd_of_mul_dvd_mul_left pos (Nat.add_modEq_right_iff.mp md)

theorem jacaranda_repeat (a1 : Q*a=A+2^i*z) (a2 : Q*b=A+2^j*z) (lt : i<j) :
    Q∣2^(j-i)*A-A := by
  have link : 2^(j-i)*(Q*a)=2^(j-i)*A+2^j*z := by
    rw [a1,mul_add,←mul_assoc (2^(j-i)) (2^i),←pow_add,Nat.sub_add_cancel lt.le]
  rw [mul_left_comm] at link
  have both := Nat.dvd_sub (dvd_mul_right Q (2^(j-i)*a)) (dvd_mul_right Q b)
  rwa [show Q*(2^(j-i)*a)-Q*b=2^(j-i)*A-A by omega] at both

#print axioms jacaranda_state
#print axioms jacaranda_repeat

end FiveSeedForest
