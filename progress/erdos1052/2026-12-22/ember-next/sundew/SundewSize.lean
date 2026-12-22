import SundewDistance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem sundew_size (val : (e:ℤ)*Δ=c*2^r+q+X-3)
    (co : c.natAbs≤2^L) (upper : q<2^m)
    (xv : X.natAbs≤2^m) (bm : m≤B) (bl : L+r≤B) (bp : 2≤B) :
    e*Δ.natAbs<4*2^B := by
  have small := (Nat.mul_le_mul_right (2^r) co).trans (show 2^L*2^r≤2^B by
    rw [←pow_add];exact Nat.pow_le_pow_right (by decide) bl)
  have le := Nat.pow_le_pow_right (by decide : 0<2) bm
  have high := Nat.pow_le_pow_right (by decide : 0<2) bp
  have cp : (c*2^r).natAbs≤2^B := by
    rw [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide];exact small
  rw [←Int.natAbs_natCast e,←Int.natAbs_mul,val]
  omega

theorem sundew_radius (co : c.natAbs≤2^L) (size : Δ.natAbs<2^(B+3-a))
    (le : a≤B+1) : (3+c*Δ).natAbs≤2^(L+B+4-a) := by
  have small := Nat.mul_le_mul co size.le
  rw [←Int.natAbs_mul,←pow_add] at small
  have high := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤L+(B+3-a) by omega)
  rw [show L+B+4-a=L+(B+3-a)+1 by omega,pow_succ]
  omega

#print axioms sundew_size
#print axioms sundew_radius

end FiveSeedForest
