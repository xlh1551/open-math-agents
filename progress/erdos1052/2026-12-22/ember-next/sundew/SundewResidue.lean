import SundewSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem sundew_identity (val : (q:ℤ)+X+e*k=3+((2^u:ℕ):ℤ))
    (rep : (e:ℤ)=2^a+c) (split : u=a+r) (dd : Δ=2^r-k) :
    (e:ℤ)*Δ=c*2^r+q+X-3 := by
  push_cast at val
  rw [split,pow_add] at val
  rw [dd,mul_sub,rep,add_mul]
  rw [rep] at val
  linarith only [val]

theorem sundew_residue (val : (e:ℤ)*Δ=c*2^r+q+X-3)
    (rep : (e:ℤ)=2^a+c) (xv : X.natAbs=2^v)
    (wa : w≤a) (wr : w≤r) (wv : w≤v) :
    (q:ℤ) ≡ 3+c*Δ [ZMOD 2^w] := by
  have dv : (2:ℤ)^w∣X := by
    rw [Int.natAbs_dvd_natAbs.symm,Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide,xv]
    exact pow_dvd_pow _ wv
  rw [rep,add_mul] at val
  apply Int.modEq_iff_dvd.mpr
  rw [show 3+c*Δ-q=c*2^r+X-2^a*Δ by omega]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ wr) c) dv)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ wa) _)

#print axioms sundew_identity
#print axioms sundew_residue

end FiveSeedForest
