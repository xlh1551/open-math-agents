import HawthornRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem haw_low_square (big : 8≤a) (gap : t+6≤a)
    (left : 31*2^a≤32*X) (right : 32*X≤33*2^a) (sq : q=1+2*T^2)
    (near : T≤2^t+X) (close : X≤T+2^t) :
    3*2^(2*a+1)+4≤4*q ∧ 8*q≤9*2^(2*a+1) := by
  have lg : 256≤2^a := Nat.pow_le_pow_right (by decide : 0<2) big
  have sm := Nat.pow_le_pow_right (by decide : 0<2) gap
  rw [pow_add] at sm
  obtain ⟨lo,hi⟩ := haw_square lg (T:=T) (by omega) (by omega)
  have lim := Nat.pow_le_pow_left lg 2
  rw [pow_succ (2:ℕ) (2*a),mul_comm 2 a,pow_mul]
  constructor <;> omega

theorem haw_lower (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (time : u=2*t+1) (big : 8≤a) (base : 8≤k) (dense : a+5≤2*k)
    (left : 31*2^a≤32*R.natAbs) (right : 32*R.natAbs≤33*2^a) (dv : (2:ℤ)^k∣R) :
    (q:ℤ)≠1+2*(2^t-R)^2 := by
  intro eq
  have rp : 0<R.natAbs := by have : 0<2^a := by positivity
                             omega
  have div : 2^k∣R.natAbs := by
    obtain ⟨z,hz⟩ := dv
    exact ⟨z.natAbs,by rw [hz];simp [Int.natAbs_mul,Int.natAbs_pow]⟩
  have lim := haw_bound bad H (haw_div time dv eq)
  rw [time] at lim
  obtain ⟨ev,up,T,sq,near,close⟩ := haw_lower_data bad H time rp eq
  have dn := bell_quotient H
  have gap := haw_split big base dense right lim dn up sq near (Nat.le_of_dvd rp div)
  obtain ⟨lo,hi⟩ := haw_low_square big gap left right sq near close
  exact haw_middle (bell_band bad H) H.upper dn (by omega) (by omega) lo hi

#print axioms haw_low_square
#print axioms haw_lower

end FiveSeedForest
