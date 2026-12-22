import YuccaFirst

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_input (H : PeonyLower e d j h u q) (odd : Odd e) (legal : Ivy (d-1))
    (r : d%8=1) (le : 2*u≤j) (wl : 3≤w) (wu : w≤u) (cap : q<2^w) :
    YuccaInput u w d q := by
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by have := H.below;unfold elmDistance;omega]
    exact H.first
  have lo := (fern_positive legal H.big odd H.dvd H.split eq).2
  have main := H.main.of_dvd (pow_dvd_pow 2 (show u+u≤j by omega))
  rw [pow_add] at main
  exact ⟨wl,wu,r,acacia_odd eq (by omega),legal,cap,lo,main⟩

theorem yucca_edge_cap (H : PeonyLower e d j h u q) (odd : Odd e) (legal : Ivy (d-1))
    (cap : 4*q^2≤25*2^u) : 3≤u ∧ q<2^((u+3)/2) := by
  have ou := Nat.odd_iff.mp odd
  have split := H.split
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by have := H.below;unfold elmDistance;omega]
    exact H.first
  have lo := (fern_positive legal H.big odd H.dvd split eq).1
  constructor
  · by_contra! no
    rw [show u=1 by omega] at cap lo
    by_cases b : q≤3
    · have := Nat.pow_le_pow_left b 2;omega
    have := Nat.pow_le_pow_left (show 4≤q by omega) 2
    omega
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,show (u+3)/2*2=u+3 by omega,pow_add]
  have : 0<2^u := by positivity
  omega

#print axioms yucca_input
#print axioms yucca_edge_cap

end FiveSeedForest
