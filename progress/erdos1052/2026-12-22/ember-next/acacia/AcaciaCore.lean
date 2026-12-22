import AspenArithmetic
import Mathlib.RingTheory.Coprime.Lemmas

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acacia_one {X : ℤ} (ne : X≠0) : 1≤X^2 := by
  have : 0<X^2 := sq_pos_of_ne_zero ne
  omega

theorem acacia_estimate {P Q R X Y : ℤ} (xn : X≠0) (yn : Y≠0)
    (eq : P*X^2+R*Y^2=Q*(1-X*Y)) : P*R≤Q^2 := by
  have one := acacia_one (mul_ne_zero xn yn)
  have bound : (1-X*Y)^2≤4*(X*Y)^2 := by
    nlinarith only [sq_nonneg (X*Y+1),one]
  apply le_of_mul_le_mul_right _ (show 0<4*(X*Y)^2 by omega)
  calc
    P*R*(4*(X*Y)^2) ≤ (P*X^2+R*Y^2)^2 := by
      nlinarith only [sq_nonneg (P*X^2-R*Y^2)]
    _ = Q^2*(1-X*Y)^2 := by rw [eq,mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (sq_nonneg _)

theorem acacia_extract {X Y Q : ℤ} (odd : Odd (X+Q*Y))
    (eq : X^2+Q*X*Y+2^u*Y^2=Q*2^k) (lo : m≤u) (hi : m≤k) :
    (2:ℤ)^m∣X := by
  have cop : IsCoprime (2:ℤ) (X+Q*Y) := by
    obtain ⟨n,hn⟩ := odd
    exact ⟨-n,1,by rw [hn];ring⟩
  apply cop.pow_left.dvd_of_dvd_mul_right
  rw [show X*(X+Q*Y) = Q*2^k-2^u*Y^2 by rw [←eq];ring]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ lo) _)

theorem acacia_step {X Y Q : ℤ} (pos : 0<u)
    (cop : IsCoprime ((2:ℤ)^u*X) Y) (odd : Odd (2^u*X+Q*Y))
    (eq : (2^u*X)^2+Q*(2^u*X)*Y+2^u*Y^2=Q*2^k) (le : u≤k) :
    IsCoprime (Q*X+Y) (-X) ∧ Odd ((Q*X+Y)+Q*(-X)) ∧
    (Q*X+Y)^2+Q*(Q*X+Y)*(-X)+2^u*(-X)^2=Q*2^(k-u) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,s,link⟩ := cop
    refine ⟨s,s*Q-p*2^u,?_⟩
    linear_combination link
  · rw [show Q*X+Y+Q*(-X)=Y by ring]
    apply Int.odd_iff.mpr
    by_contra! bad
    have := dvd_mul_of_dvd_right (show 2∣Y by omega) Q
    have := dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) (by omega : u≠0)) X
    obtain ⟨n,hn⟩ := odd
    omega
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^u≠0)
  calc
    _ = (2^u*X)^2+Q*(2^u*X)*Y+2^u*Y^2 := by ring
    _ = Q*2^k := eq
    _ = _ := by rw [mul_left_comm,←pow_add,Nat.add_sub_of_le le]

#print axioms acacia_one
#print axioms acacia_estimate
#print axioms acacia_extract
#print axioms acacia_step

end FiveSeedForest
