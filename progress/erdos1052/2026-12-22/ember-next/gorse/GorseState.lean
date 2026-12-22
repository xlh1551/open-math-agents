import GorsePeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem gorse_state (eight : d%8=1) (odd : A%2=1) (gt : 2*A≤Q)
    (hit : 2^w∣Q*d+A) (ip : 0 < i) (endpt : i+m≤w) :
    ∃ a z : ℕ, Q*a+A=2^i*z ∧ 0<z ∧ z≤Q ∧
      2^m∣Q*((d-1)/2^i)+z := by
  let a := (d-1)%2^i+1
  let x := (d-1)/2^i
  have pos : 0<2^i := by positivity
  have eq : d=2^i*x+a := by
    have := Nat.div_add_mod (d-1) (2^i)
    unfold x a
    omega
  have low : a<2^i := by
    have le : a≤2^i := Nat.mod_lt _ pos
    have ev := dvd_pow_self 2 ip.ne'
    have := dvd_mul_of_dvd_left ev x
    omega
  have dec : Q*d+A=2^i*(Q*x)+(Q*a+A) := by
    calc
      _ = Q*(2^i*x+a)+A := congrArg (fun t => Q*t+A) eq
      _ = _ := by ring
  have dv := (pow_dvd_pow 2 endpt).trans hit
  rw [pow_add,dec] at dv
  have aux := (dvd_mul_right _ _).trans dv
  obtain ⟨z,link⟩ := (Nat.dvd_add_right (dvd_mul_right _ _)).mp aux
  refine ⟨a,z,link,?_,?_,?_⟩
  · by_contra! no
    rw [show z=0 by omega,mul_zero] at link
    omega
  · apply Nat.le_of_mul_le_mul_left _ pos
    have upper := Nat.mul_le_mul_left Q (show a+1≤2^i from low)
    rw [Nat.mul_succ,mul_comm Q (2^i)] at upper
    omega
  rw [link,←mul_add] at dv
  exact Nat.dvd_of_mul_dvd_mul_left pos dv

theorem gorse_repeat (a1 : Q*a+A=2^i*z) (a2 : Q*b+A=2^j*z)
    (lt : i<j) : Q∣2^(j-i)*A-A := by
  have link : Q*b+A=2^(j-i)*(Q*a+A) := by
    rw [a1,←mul_assoc,←pow_add,Nat.sub_add_cancel lt.le,a2]
  rw [mul_add,mul_left_comm] at link
  have both := Nat.dvd_sub (dvd_mul_right Q b) (dvd_mul_right Q (2^(j-i)*a))
  rwa [show Q*b-Q*(2^(j-i)*a)=2^(j-i)*A-A by omega] at both

#print axioms gorse_state
#print axioms gorse_repeat

end FiveSeedForest
