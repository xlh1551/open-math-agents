import YarrowTerms

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yarrow_div (H : PeonyLower e d j h u q)
    (cut : YarrowCut j (2^j-d) v k n a b T C) :
    2^b ∣ yarrowLow u q T ∧ 2^min j (u+2*b) ∣ yarrowRest u b C q T := by
  have main := yarrow_split H cut.val
  have dv : 2^min j (u+2*b) ∣ yarrowRest u b C q T := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (min_le_right j (u+2*b))) (C^2))).mpr
    rw [main]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (min_le_left _ _)) _
  have dl := dvd_trans (pow_dvd_pow 2
    (show b≤min j (u+2*b) by have := cut.width;omega)) dv
  exact ⟨(Nat.dvd_add_iff_right (dvd_mul_right (2^b) ((2*2^u*T+q)*C))).mpr dl,dv⟩

theorem yarrow_limit (H : PeonyLower e d j h u q) (near : (2^j-d)*2^h≤2*2^j) :
    2^j-d≤2^(j-h+1) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^h)
  rw [←pow_add,show j-h+1+h=j+1 by have := H.ha;omega,pow_succ']
  exact near

theorem yarrow_bounds (H : PeonyLower e d j h u q)
    (cut : YarrowCut j (2^j-d) v k n a b T C)
    (near : (2^j-d)*2^h≤2*2^j) (small : 2*q≤2^u) :
    b<u+2*a+2 ∧ min j (u+2*b)<u+(j-h)+a+3 ∧ b≤j-h := by
  have pos : 0<T := lt_of_lt_of_le (by positivity) cut.base
  obtain ⟨dl,dr⟩ := yarrow_div H cut
  have limit := yarrow_limit H near
  have left := Nat.le_of_dvd (show 0<yarrowLow u q T by unfold yarrowLow;omega) dl
  have right := Nat.le_of_dvd (show 0<yarrowRest u b C q T by unfold yarrowRest yarrowLow;omega) dr
  have cp : 0<C := by have := cut.odd;omega
  have bc := Nat.le_mul_of_pos_right (2^b) cp
  refine ⟨(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (left.trans_lt (yarrow_low pos cut.cap small)),
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (right.trans_lt (yarrow_rest cut.val pos cut.cap small limit)),?_⟩
  have := cut.val
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show 2^b<2^(j-h+1) by omega))

#print axioms yarrow_div
#print axioms yarrow_limit
#print axioms yarrow_bounds

end FiveSeedForest
