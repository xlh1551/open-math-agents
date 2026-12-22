import PetuniaRates

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pet_safe (b : OxalFive (2^n) A a (2^t*A^2)) (large : 7≤n)
    (eight : A%8=7) (kp : 2≤k) (kt : k<t)
    (sign : a=1+2^k*z ∨ a+1=2^k*z) : t≠3 ∨ ¬Odd z := by
  by_cases eq : t=3
  · right
    intro odd
    have := Nat.odd_iff.mp odd
    rw [show k=2 by omega,show (2:ℕ)^2=4 by decide] at sign
    rw [eq] at b
    exact pet_forbidden b (pow_dvd_pow 2 large) eight (by omega)
  exact Or.inl eq

theorem pet_exclude (b : OxalFive (2^n) A a (2^t*A^2)) (large : 7≤n)
    (room : t+3≤n) (tp : 3≤t) (ot : Odd t) (eight : A%8=7) (odd : Odd a) : False := by
  obtain ⟨k,z,C,kp,kt,nz,sign⟩ := pet_choose odd tp
  have caseC : C=0 ∨ C=petC k := sign.imp And.left And.left
  have safe := pet_safe b large eight kp kt (sign.imp And.right And.right)
  have link : (C=0 ∧ a=1+2^k*z) ∨ (C≠0 ∧ a+1=2^k*z) := by
    rcases sign with pos|⟨rfl,neg⟩
    · exact Or.inl pos
    exact Or.inr ⟨by unfold petC;positivity,neg⟩
  let R := 2^(t-k)*A^2
  have scale : 2^t*A^2=2^k*R := by
    unfold R
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le kt.le]
  obtain ⟨row,parity⟩ := pet_row kp kt ot eight nz safe caseC
  obtain ⟨ec,ex⟩ := pet_vanish R tp safe (A:=A) rfl
  have rate := pet_rates scale link odd (pow_dvd_pow 2 kp) ec ex row parity
  have space : 2^k*16∣2^n := by
    rw [show 16=(2:ℕ)^4 by decide,←pow_add]
    exact pow_dvd_pow _ (by omega)
  exact oxal_refute b (by omega : 0<k) space (pet_mod kp caseC) rate
    (pet_pairs A scale link) (Nat.odd_iff.mpr (by omega)) odd
    (dvd_mul_of_dvd_left (dvd_pow_self 2 ot.pos.ne') _)

#print axioms pet_safe
#print axioms pet_exclude

end FiveSeedForest
