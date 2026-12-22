import ThymeReverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z t : ℤ}

theorem thyme_mod (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u])
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (mu : m≤u) (mw : m≤w) :
    (q:ℤ)^(n+1)*x ≡ -1 [ZMOD (2:ℤ)^m] := by
  rw [pow_succ,mul_assoc]
  apply Int.ModEq.trans _ (rev.of_dvd (pow_dvd_pow _ mu))
  apply Int.ModEq.mul_left
  apply Int.modEq_iff_dvd.mpr
  rw [←neg_sub,id]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ mw) _)

theorem thyme_mod_norm (eq : 1+x*z=(2:ℤ)^w*t)
    (norm : (q:ℤ)*t=2^r*x^2+z^2) (mw : m≤w) (mr : m≤r) :
    (q:ℤ)*t*x^2 ≡ 1 [ZMOD (2:ℤ)^m] := by
  have hit : x*z ≡ -1 [ZMOD (2:ℤ)^m] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -1-x*z= -(1+x*z) by ring,eq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ mw) _)
  have red : (q:ℤ)*t ≡ z^2 [ZMOD (2:ℤ)^m] := by
    rw [norm,Int.add_modEq_right_iff]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ mr) _
  apply (red.mul_right _).trans
  rw [mul_comm,←mul_pow]
  simpa only [neg_sq,one_pow] using hit.pow 2

theorem thyme_mod_left (initial : (q:ℤ)^(n+1)*x ≡ -1 [ZMOD (2:ℤ)^m])
    (norm : (q:ℤ)*t*x^2 ≡ 1 [ZMOD (2:ℤ)^m]) :
    t^(n+1)*(-x)^(2*n+1) ≡ 1 [ZMOD (2:ℤ)^m] := by
  have fact : ((q:ℤ)*t*x^2)^(n+1) = ((q:ℤ)^(n+1)*x) * (t^(n+1)*x^(2*n+1)) := by
    rw [mul_pow,mul_pow,←pow_mul,show 2*(n+1)=2*n+1+1 by omega,pow_succ x]
    ring
  have h := norm.pow (n+1)
  rw [fact,one_pow] at h
  have k := (initial.symm.mul_right _).trans h
  rw [show (-x)^(2*n+1)= -(x^(2*n+1)) by rw [pow_succ,pow_succ, pow_mul,pow_mul,neg_sq];ring]
  simpa only [mul_neg,neg_one_mul] using k

theorem thyme_mod_right (initial : (q:ℤ)^(n+1)*x ≡ -1 [ZMOD (2:ℤ)^m])
    (norm : (q:ℤ)*t*z^2 ≡ 1 [ZMOD (2:ℤ)^m]) (hit : x*z ≡ -1 [ZMOD (2:ℤ)^m]) :
    t^(n+1)*z^(2*n+3) ≡ 1 [ZMOD (2:ℤ)^m] := by
  have fact : ((q:ℤ)*t*z^2)^(n+1)*(x*z) = ((q:ℤ)^(n+1)*x) * (t^(n+1)*z^(2*n+3)) := by
    rw [mul_pow,mul_pow,←pow_mul,show 2*n+3=2*(n+1)+1 by omega,pow_succ z]
    ring
  have h := (norm.pow (n+1)).mul hit
  rw [fact,one_pow,one_mul] at h
  have k := (initial.symm.mul_right _).trans h
  simpa only [neg_one_mul,neg_neg] using k.neg

#print axioms thyme_mod
#print axioms thyme_mod_norm
#print axioms thyme_mod_left
#print axioms thyme_mod_right

end FiveSeedForest
