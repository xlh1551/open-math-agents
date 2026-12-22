import OleanderDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem oleander_minus_root (le : 8≤b) (dv : 8∣b) (val : q+4*b=1+6*b^2) :
    ∃x : ℕ,x%2=1 ∧ x^2+2*b^2 ≡ x*q [MOD 128*b^5] ∧ 32*b^5≤x ∧ x<48*b^5 := by
  obtain ⟨v,vb⟩ := Nat.exists_eq_add_of_le le
  let x := 1470689+932412*v+236356*v^2+29944*v^3+1896*v^4+48*v^5
  let y := 515557+267102*v+51828*v^2+4464*v^3+144*v^4
  refine ⟨x,by unfold x;omega,?_,?_,?_⟩
  · have id : x^2+2*b^2=x*q+128*b^5+16*b^6*y := by
      apply Nat.add_right_cancel (show _ + x*(4*b) = _ + x*(4*b) from ?_)
      rw [show x*q+128*b^5+16*b^6*y+x*(4*b)=x*(q+4*b)+128*b^5+16*b^6*y by ring,val,vb]
      unfold x y
      ring
    obtain ⟨l,hl⟩ := dv
    have fac : x^2+2*b^2=x*q+128*b^5*(1+l*y) := by rw [id,hl];ring
    rw [fac]
    simp [Nat.ModEq]
  · rw [vb]
    unfold x
    ring_nf
    omega
  rw [vb]
  unfold x
  ring_nf
  omega

theorem oleander_minus (le : 3≤s) (val : q+4*2^s=1+6*(2^s)^2) :
    OleanderDigit (2*s+1) q := by
  obtain ⟨x,odd,hit,lo,hi⟩ := oleander_minus_root (Nat.pow_le_pow_right (by decide : 0<2) le)
    (pow_dvd_pow 2 le) val
  have step : 2^(2*s+1)=2*(2^s)^2 := by rw [pow_succ',mul_comm 2 s,pow_mul]
  have exp : 2^(s*5+4)=16*(2^s)^5 := by rw [pow_add,pow_mul,mul_comm];rfl
  refine ⟨s*5+4,x,by omega,odd,?_,?_,?_⟩
  · rw [exp,step,←mul_assoc]
    exact hit
  · rw [exp,←mul_assoc];exact lo
  rw [exp,←mul_assoc];exact hi

theorem oleander_digit (nine : 9≤q) (val : OleanderValue u q) (odd : u%2=1) : OleanderDigit u q := by
  by_cases sm : u<7
  · exact oleander_small nine val odd sm
  let s := u/2
  have le : 3≤s := by unfold s;omega
  have eq : u=2*s+1 := by unfold s;omega
  have step : 2^u=2*(2^s)^2 := by rw [eq,pow_succ',mul_comm 2 s,pow_mul]
  have tail : 2^((u+3)/2)=4*2^s := by rw [show (u+3)/2=2+s by omega,pow_add];rfl
  unfold OleanderValue at val
  rw [step,tail] at val
  rw [eq]
  rcases val with plus|minus
  · exact oleander_plus le (by omega)
  exact oleander_minus le (by omega)

#print axioms oleander_minus_root
#print axioms oleander_minus
#print axioms oleander_digit

end FiveSeedForest
