import UvulariaDistance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem uvularia_identity (val : (q:ℤ)+X+e*k=3+((2^u:ℕ):ℤ))
    (rep : (A:ℤ)*e=C*2^a+c) (split : u=a+r) (dd : Δ=A*2^r-C*k) :
    (e:ℤ)*Δ=c*2^r+C*(q+X-3) := by
  push_cast at val
  rw [split,pow_add] at val
  rw [dd]
  linear_combination (2:ℤ)^r * rep - (C:ℤ) * val

theorem uvularia_residue (val : (e:ℤ)*Δ=c*2^r+C*(q+X-3))
    (rep : (A:ℤ)*e=C*2^a+c) (xv : X.natAbs=2^v)
    (wa : w≤a) (wr : w≤r) (wv : w≤v) :
    ((A*C:ℕ):ℤ)*q ≡ 3*((A*C:ℕ):ℤ)+c*Δ [ZMOD 2^w] := by
  have dv : (2:ℤ)^w∣X := by
    rw [Int.natAbs_dvd_natAbs.symm,Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide,xv]
    exact pow_dvd_pow _ wv
  apply Int.modEq_iff_dvd.mpr
  push_cast
  rw [show 3*((A:ℤ)*C)+c*Δ-A*C*q=A*(c*2^r+C*X)-C*2^a*Δ by
    linear_combination (A:ℤ)*val - Δ*rep]
  exact dvd_sub (dvd_mul_of_dvd_right
    (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ wr) c) (dvd_mul_of_dvd_right dv _)) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ wa) _) _)

#print axioms uvularia_identity
#print axioms uvularia_residue

end FiveSeedForest
