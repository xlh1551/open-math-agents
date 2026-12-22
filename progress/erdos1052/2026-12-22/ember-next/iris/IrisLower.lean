import IrisWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_inverse (H : PeonyLower e d j h u q) :
    q*d ≡ 1 [MOD 2^u] := by
  rw [mul_comm,←H.first]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)

theorem iris_lower (H : PeonyLower e d j h u q) (odd : Odd e)
    (legal : Ivy (d-1)) (edge : e+1=4*h)
    (large : 12≤h) (gap : h+6≤j) (uj : u≤j)
    (tight : 4096*(2^j-d)≤7697*2^(j-h)) :
    4*q^2≤25*2^u ∧ u^2+6*(j%u)≤3*e+9*u := by
  have split := H.split
  have parity := Nat.odd_iff.mp odd
  have up : 0<u := by omega
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by have := H.below;unfold elmDistance;omega]
    exact H.first
  have cap := iris_cap H edge large gap tight
  have lo := (fern_positive legal H.big odd H.dvd split eq).1
  have big : 1<q := by
    by_contra! no
    have := Nat.pow_le_pow_left no 2
    have : 0<2^u := by positivity
    omega
  obtain ⟨x,xp,S,_⟩ := gardenia_initial big H.below eq
  exact ⟨cap,iris_width S xp legal (by have := H.big;omega) (acacia_odd eq up)
    (iris_inverse H) (by omega) cap up uj split⟩

#print axioms iris_inverse
#print axioms iris_lower

end FiveSeedForest
