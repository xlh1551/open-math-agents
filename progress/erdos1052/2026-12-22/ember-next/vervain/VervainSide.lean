import UmberGlobal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- The block associated with p is wholly on one side of the divisor pair. -/
def VervainSide (e d p : ℕ) : Prop :=
  2^(e/p)+1∣d ∨ (2^(e/p)+1)*d∣2^e+1

def VervainAdmissible (F : NettleForest) (e p : ℕ) : Prop :=
  (∀a∈F.nodes,Nat.Prime a) ∨ F.value.Prime ∨ VervainSide e F.value p

theorem vervain_coprime (fac : e=p*v) (odd : Odd p) (dvd : d∣2^e+1)
    (cop : Nat.Coprime (2^v+1) d) : VervainSide e d p := by
  have pp : 0<p := by have := Nat.odd_iff.mp odd;omega
  have hit : 2^v+1∣2^e+1 := by
    rw [fac,mul_comm,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^v) 1
  right
  rw [show e/p=v by rw [fac,Nat.mul_div_cancel_left _ pp]]
  exact cop.mul_dvd_of_dvd_of_dvd hit dvd

theorem vervain_partner {P : ℕ} (fac : e=p*v) (pp : 0<p) (vp : 0<v)
    (side : VervainSide e d p) (dp : 0<d) (choice : P=1 ∨ P=2^u)
    (eq : P*d*(H+Y)=H^2+B) (sq : H^2=B*2^e) :
    2^v+1∣d ∨ 2^v+1∣H+Y := by
  unfold VervainSide at side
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
  rw [mul_right_comm P,eq,sq,←mul_add_one]
  exact dvd_mul_of_dvd_right dv _

theorem vervain_sign {P : ℕ} (side : U∣d ∨ U∣H+Y) (link : 2*P*d+x=2*H+q)
    (sum : 2*Y=x+q) (shift : H=R*T^n) :
    ∃ z : ℤ, z^2=(x:ℤ)^2 ∧ (U:ℤ)∣z+q+2*R*(T:ℤ)^n := by
  rcases side with left|right
  · refine ⟨-(x:ℤ),by ring,?_⟩
    have val : (2:ℤ)*P*d+x=2*H+q := by exact_mod_cast link
    rw [shift] at val
    rw [show -(x:ℤ)+q+2*R*(T:ℤ)^n=2*P*d by push_cast at val;linarith]
    exact dvd_mul_of_dvd_right (by exact_mod_cast left : (U:ℤ)∣d) _
  refine ⟨(x:ℤ),rfl,?_⟩
  have twice := dvd_mul_of_dvd_right right 2
  rw [mul_add,sum,shift,←mul_assoc,add_comm (2*R*T^n)] at twice
  exact_mod_cast twice

#print axioms vervain_coprime
#print axioms vervain_partner
#print axioms vervain_sign

end FiveSeedForest
