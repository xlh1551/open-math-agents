import StarwortPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem sundew_distance (ap : 2≤a) (low : 2^(a-1)≤e) (dp : 2≤Δ.natAbs)
    (bound : e*Δ.natAbs<4*2^B) :
    a≤B+1 ∧ Δ.natAbs<2^(B+3-a) := by
  rw [show 4=2^2 by decide,←pow_add] at bound
  have lt := (Nat.mul_le_mul low dp).trans_lt bound
  rw [←pow_succ,Nat.sub_add_cancel (by omega)] at lt
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp lt
  refine ⟨by omega,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤2^(a-1))
  rw [←pow_add,show a-1+(B+3-a)=2+B by omega]
  exact (Nat.mul_le_mul_right _ low).trans_lt bound

theorem sundew_even (H : GingerRecord e d j h u g m q k)
    (rp : 2≤r) : 2≤((2:ℤ)^r-k).natAbs := by
  have := hyssop_even H
  have four : 4∣2^r := pow_dvd_pow 2 rp
  rw [show (2:ℤ)^r=((2^r:ℕ):ℤ) by norm_cast]
  omega

#print axioms sundew_distance
#print axioms sundew_even

end FiveSeedForest
