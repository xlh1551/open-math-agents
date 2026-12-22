import PeonyEliminate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_sign (ep : e.Prime) (odd : Odd e) (scale : 2*w+8*a=(e-1)*3+2*t) :
    (2:ZMod e)^w*2^(4*a)=2^t ∨ (2:ZMod e)^w*2^(4*a)=-(2:ZMod e)^t := by
  let : Fact e.Prime := ⟨ep⟩
  have fer := Nat.ModEq.pow_card_sub_one_eq_one ep (Nat.coprime_two_left.mpr odd)
  have f := (ZMod.natCast_eq_natCast_iff _ _ _).mpr fer
  push_cast at f
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [←pow_add,←pow_mul,show (w+4*a)*2=(e-1)*3+t*2 by omega,pow_add,pow_mul,f,one_pow,
    one_mul,pow_mul]

theorem peony_rescale {W T U V Z : ZMod e}
    (eq : 81*Z^3+144*V^2*Z=216*V*Z^2+16*U^4)
    (sign : W*Z=T ∨ W*Z= -T) :
    81*T^3+144*V^2*T*W^2=216*V*T^2*W+16*U^4*W^3 ∨
    81*T^3+144*V^2*T*W^2+(216*V*T^2*W+16*U^4*W^3)=0 := by
  have h : 81*(W*Z)^3+144*V^2*(W*Z)*W^2=216*V*(W*Z)^2*W+16*U^4*W^3 := by
    linear_combination W^3*eq
  rcases sign with pos|neg
  · rw [pos] at h
    exact Or.inl h
  rw [neg] at h
  right
  linear_combination -h

def peonyA (T V W : ℕ) := 81*T^3+144*V^2*T*W^2
def peonyB (T U V W : ℕ) := 216*V*T^2*W+16*U^4*W^3

theorem peony_congruence (H : PeonyLower e d a h u q) (ep : e.Prime) (odd : Odd e)
    (ne : ¬3∣d) (le : e≤3*a) (rp : 0<R)
    (eq : (2^a-d)^3+2^(3*a-e)=d*R) (scale : 2*w+8*a=(e-1)*3+2*t) :
    let A := peonyA (2^t) (2*R-1) (2^w)
    let B := peonyB (2^t) (R+1) (2*R-1) (2^w)
    (A ≡ B [MOD e]) ∨ (A+B ≡ 0 [MOD e]) := by
  intro A B
  have rel := peony_rescale (peony_reduce H ep odd ne le rp eq) (peony_sign ep odd scale)
  rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff]
  unfold A B peonyA peonyB
  push_cast at rel ⊢
  exact rel

#print axioms peony_sign
#print axioms peony_rescale
#print axioms peony_congruence

end FiveSeedForest
