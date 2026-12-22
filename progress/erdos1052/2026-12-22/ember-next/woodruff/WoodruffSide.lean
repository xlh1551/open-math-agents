import VervainCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- Allow a multiplier on either member of the divisor pair. -/
def WoodruffSide (e d p M : ℕ) : Prop :=
  2^(e/p)+1∣M*d ∨ (2^(e/p)+1)*d∣M*(2^e+1)

theorem woodruff_partner {P : ℕ} (fac : e=p*v) (pp : 0<p) (vp : 0<v)
    (side : WoodruffSide e d p M) (dp : 0<d) (choice : P=1 ∨ P=2^u)
    (eq : P*d*(H+Y)=H^2+B) (sq : H^2=B*2^e) :
    2^v+1∣M*d ∨ 2^v+1∣M*(H+Y) := by
  unfold WoodruffSide at side
  rw [show e/p=v by rw [fac,Nat.mul_div_cancel_left _ pp]] at side
  rcases side with hit|dv
  · exact Or.inl hit
  have od : Odd (2^v+1) := by
    have := pow_dvd_pow 2 (show 1≤v by omega)
    exact Nat.odd_iff.mpr (by omega)
  have cp : Nat.Coprime (2^v+1) P := by
    rcases choice with rfl|rfl
    · simp
    exact (Nat.coprime_two_right.mpr od).pow_right _
  right
  apply cp.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_right dp).mp
  rw [show P*(M*(H+Y))*d=M*(P*d*(H+Y)) by ring,eq,sq,←mul_add_one,mul_left_comm M B]
  exact dvd_mul_of_dvd_right dv _


theorem woodruff_sign {P : ℕ} (side : U∣M*d ∨ U∣M*(H+Y))
    (link : 2*P*d+x=2*H+q) (sum : 2*Y=x+q) (shift : H=R*T^n) :
    ∃ z : ℤ, z^2=((M*x:ℕ):ℤ)^2 ∧
      (U:ℤ)∣z+↑(M*q)+2*↑(M*R)*(T:ℤ)^n := by
  rw [mul_add M H Y] at side
  have link' : 2*P*(M*d)+M*x=2*(M*H)+M*q := by
    calc
      _ = M*(2*P*d+x) := by ring
      _ = _ := by rw [link];ring
  exact vervain_sign side link' (show 2*(M*Y)=M*x+M*q by rw [mul_left_comm,sum,mul_add])
    (show M*H=M*R*T^n by rw [shift,mul_assoc])

#print axioms woodruff_partner
#print axioms woodruff_sign

end FiveSeedForest
