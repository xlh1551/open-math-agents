import UvulariaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem uvularia_costs (split : u=a+r) (scale : 2*m=u+g)
    (size : B=max (2*L+r) (L+m)) (le : a≤B+1)
    (xval : x=u+g+4*L+2-2*a) (time : w=min a r) (tv : t=u-2*w) :
    u=2*w+t ∧ 2*a+x=u+g+4*L+2 ∧ 2*L≤x ∧ t≤x+g+2 ∧
    L+B+3-a≤x+2 ∧ a≤w+t := by
  omega

theorem uvularia_radius (ac : A≤2^L) (cc : C≤2^L) (co : c.natAbs≤2^L)
    (size : Δ.natAbs<2^(B+3-a)) (le : a≤B+1)
    (large : 2*L≤x) (cost : L+B+3-a≤x+2) :
    ((A*C:ℕ):ℤ).natAbs≤2^(x+3) ∧ (3*((A*C:ℕ):ℤ)+c*Δ).natAbs≤2^(x+3) := by
  have prod : A*C≤2^x := by
    apply (Nat.mul_le_mul ac cc).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have small := Nat.mul_le_mul co size.le
  rw [←Int.natAbs_mul,←pow_add] at small
  have ct := small.trans (Nat.pow_le_pow_right (by decide) (by omega : L+(B+3-a)≤x+2))
  rw [pow_add 2 x 2] at ct
  rw [pow_add 2 x 3,Int.natAbs_natCast]
  omega

#print axioms uvularia_costs
#print axioms uvularia_radius

end FiveSeedForest
