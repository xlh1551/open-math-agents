import ElderRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem elder_growth (H : ElderData e d j u t q) (eq : (q:ℤ)=2^u+(1-2^t*r)^2)
    (low : 2^g*2^u<16*q^2) (big : 180 < |r|) :
    (2:ℤ)^g<4608*r^8 := by
  have ht := H.time
  have bd := elder_range H eq
  have pow : ((2:ℤ)^t)^2=2*2^u := by rw [←pow_mul,mul_comm t,ht,pow_succ']
  have bnd : (2:ℤ)^u≤8*r^4 := by
    nlinarith only [pow,pow_le_pow_left₀ (by positivity) bd 2]
  have fac : 3*r^2+4≤6*r^2 := by
    rw [←sq_abs r]
    nlinarith
  have lim : (q:ℤ)≤2^u*(6*r^2) := eq.le.trans ((elder_size ht).trans
    (mul_le_mul_of_nonneg_left fac (by positivity)))
  have base : (2:ℤ)^g*2^u<16*(q:ℤ)^2 := by exact_mod_cast low
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℤ)≤2^u)
  nlinarith only [base,pow_le_pow_left₀ (by positivity) lim 2,
    mul_le_mul_of_nonneg_right bnd (by positivity : (0:ℤ)≤2^u*r^4)]

theorem elder_lower (H : NettleUpper e d f x j h q)
    (uval : u=j-x) (gval : g+4*h=e+4) : 2^g*2^u<16*q^2 := by
  have lo := H.low
  have hc := H.hc
  have lt := H.lt
  have split := H.split
  have qp : 0<q := by have := H.oq;omega
  have low : 2^(2*(j-h))<2^j*q := by
    rw [mul_comm 2,pow_mul]
    apply (Nat.pow_le_pow_left lo 2).trans_lt
    exact (Nat.le_add_right _ _).trans_lt (H.first.trans_lt
      (Nat.mul_lt_mul_of_pos_right H.below qp))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((2^j)^2))
  have id : (2^j)^2*(2^g*2^u)=16*(2^(2*(j-h)))^2 := by
    rw [show (16:ℕ)=2^4 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
    congr 1
    omega
  rw [id,mul_left_comm _ 16,←mul_pow]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left low (by decide : 2≠0)) (by decide)

#print axioms elder_growth
#print axioms elder_lower

end FiveSeedForest
