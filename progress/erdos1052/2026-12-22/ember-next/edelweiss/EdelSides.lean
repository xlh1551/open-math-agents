import EdelBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_lower (H : PeonyLower e d j h u q) (legal : WattlePath d) (odd : Odd d)
    (size : 32≤M) (lo : 100*M<e) (hi : e≤200*M) (away : e∉laurelBand M (dahliaExtra M (Nat.log 2 M)))
    (up : 0<u) (fail : e+15<4*h+Nat.log 2 e) : 2*q≤2^u := by
  by_contra! high
  have split := H.split
  obtain ⟨gap,hit⟩ := dahlia_extra_mem size hi (by omega) (by omega : 2*(j+u)=e+u)
    H.limit high fail (dahlia_lower_read H legal odd)
  obtain ⟨f,df⟩ := H.dvd
  have prod := (mul_comm f d).trans df.symm
  have sep : e=j+(j+u) := by omega
  have lt : j<j+u := by omega
  have first : 2^(j+u-j)*elmDistance d (2^j)^2+1=d*q := by
    rw [Nat.add_sub_cancel_left,show elmDistance d (2^j)=2^j-d by
      have := H.below;unfold elmDistance;omega]
    exact H.first
  obtain ⟨w,ex,_,eqw⟩ := yew_identity prod sep lt
  have wq : w=q := Nat.eq_of_mul_eq_mul_left (by have := H.big;omega : 0<d) (eqw.symm.trans first)
  subst w
  exact away (magnolia_wide_mem lo hi prod sep lt ex first (by omega) hit)

theorem edel_upper (H : NettleUpper e d f a c h q) (legal : WattlePath d)
    (size : 32≤M) (lo : 100*M<e) (hi : e≤200*M) (away : e∉laurelBand M (dahliaExtra M (Nat.log 2 M)))
    (high : 2^(c-a)<2*q) (fail : e+15<4*h+Nat.log 2 e) : False := by
  have sep : 2*c=e+(c-a) := by have := H.split;have := H.lt;omega
  obtain ⟨gap,hit⟩ := dahlia_extra_mem size hi (by omega) sep H.limit high fail
    (dahlia_upper_read H legal)
  exact away (magnolia_wide_mem lo hi H.df H.split H.lt H.ex H.second gap hit)

#print axioms edel_lower
#print axioms edel_upper

end FiveSeedForest
