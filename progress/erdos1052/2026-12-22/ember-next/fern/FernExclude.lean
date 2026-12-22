import FernFinite

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_exclude (H : PeonyLower e d j h u q) (odd : Odd e)
    (res : d%8=1) (third : d%3=1) (legal : Ivy (d-1)) (wide : 4≤j-h) :
    11*2^u<4*q^2 := by
  by_contra! hi
  have lo := fern_lower_disc H odd res
  have ht := H.high
  have split := H.split
  have parity := Nat.odd_iff.mp odd
  have up : 0<u := by omega
  have big : 1<q := by
    by_contra! no
    have := Nat.pow_le_pow_left no 2
    omega
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;have := H.below;omega]
    exact H.first
  rcases fern_tiny up big (by omega) res eq lo hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hit := (H.main.of_dvd (show 64∣2^j from pow_dvd_pow 2 (by omega : 6≤j)))
    have ev : d^2%2=1 := by rw [Nat.pow_mod,show d%2=1 by omega]
    change (32*d^2+1)%64=(d*9)%64 at hit
    have := fern_forbid _ (ivy_base legal 8)
    omega
  have md := congrArg (· % 3) H.first
  have sq : (2^j-d)^2%3=0 ∨ (2^j-d)^2%3=1 := by
    rw [Nat.pow_mod]
    have small := Nat.mod_lt (2^j-d) (by decide : 0<3)
    interval_cases (2^j-d)%3 <;> decide
  omega

#print axioms fern_exclude

end FiveSeedForest
