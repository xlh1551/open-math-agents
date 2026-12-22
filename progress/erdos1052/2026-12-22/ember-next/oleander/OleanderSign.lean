import NettleHeight
import SorrelOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def OleanderValue (u q : ℕ) :=
  q=1+3*2^u+2^((u+3)/2) ∨ q+2^((u+3)/2)=1+3*2^u

theorem oleander_sign (ep : e.Prime) (odd : Odd e) (split : e=a+c) (lt : a<c) :
    let v := (c-a+3)/2
    (2*2^c ≡ 2^v [MOD e]) ∨ (2*2^c+2^v ≡ 0 [MOD e]) := by
  intro v
  let : Fact e.Prime := ⟨ep⟩
  have parity := Nat.odd_iff.mp odd
  have ex : (c+1)*2=e-1+v*2 := by unfold v;omega
  have fer := Nat.ModEq.pow_card_sub_one_eq_one ep (Nat.coprime_two_left.mpr odd)
  have square : (2*2^c)^2 ≡ (2^v)^2 [MOD e] := by
    rw [←pow_succ',←pow_mul,ex,pow_add,pow_mul]
    simpa only [one_mul] using fer.mul_right ((2^v)^2)
  have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr square
  rw [Nat.cast_pow,Nat.cast_pow] at cast
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp cast with h|h
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  right
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_add,h,neg_add_cancel,Nat.cast_zero]

theorem oleander_exact (ep : e.Prime) (odd : Odd e) (split : e=a+c) (lt : a<c)
    (fit : x+2^((c-a+3)/2)<e) (small : q+2^((c-a+3)/2)<e)
    (hm : 2*2^c+q ≡ x [MOD e]) :
    q=x+2^((c-a+3)/2) ∨ q+2^((c-a+3)/2)=x := by
  let v := (c-a+3)/2
  rcases oleander_sign ep odd split lt with pos|neg
  · have hit := (pos.symm.add_right q).trans hm
    right
    rw [add_comm] at hit
    exact hit.eq_of_lt_of_lt small ((Nat.le_add_right _ _).trans_lt fit)
  left
  have hit := hm.add_right (2^v)
  rw [add_right_comm] at hit
  have close := (neg.symm.add_right q).trans hit
  rw [zero_add] at close
  exact close.eq_of_lt_of_lt ((Nat.le_add_right _ _).trans_lt small) fit

theorem oleander_limit (odd : u%2=1) :
    4∣2^((u+3)/2) ∧ 2^((u+3)/2)≤2^u+2 := by
  refine ⟨pow_dvd_pow 2 (show 2≤(u+3)/2 by omega),?_⟩
  by_cases one : u=1
  · rw [one];decide
  exact le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤u by omega))
    (Nat.le_add_right _ _)

#print axioms oleander_sign
#print axioms oleander_exact
#print axioms oleander_limit

end FiveSeedForest
