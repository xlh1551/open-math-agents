import HibiscusOnce

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_lower (H : PeonyLower e d j h u q) (odd : Odd e)
    (res : d%8=1) (near : (2^j-d)*2^h≤2*2^j) :
    u^2<(2*e-u)*(e+4-4*h) := by
  have parity := Nat.odd_iff.mp odd
  have split := H.split
  have high := H.high
  have hj := H.ha
  have lt := H.below
  have up : 0<u := by omega
  have ht := fern_lower H odd res near
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega]
    exact H.first
  let g := e+4-4*h
  by_cases large : u≤g
  · exact gardenia_easy up (by omega) large
  have floor := fern_lower_disc H odd res
  have big : 1<q := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    have : 0<2^u := by positivity
    omega
  by_cases disc : q^2≤4*2^u
  · by_contra! fail
    have bad : (4*j+u)*3≤u^2 := by
      rw [show 2*e-u=4*j+u by omega] at fail
      exact (Nat.mul_le_mul_left _ (show 3≤e+4-4*h by omega)).trans fail
    have delta : (2^j-d)%8=7 := by
      have := (show 8∣2^j from pow_dvd_pow 2 (by omega : 3≤j))
      omega
    have link : 2^u*(2^j-d)^2+(q*(2^j-d)+1)=2^j*q := by
      have one : 2^j-d+d=2^j := by omega
      nlinarith only [H.first,congrArg (fun w => q*w) one]
    rcases hibiscus_slow big up eq disc (by omega) bad with early|⟨ju,ub,nearby⟩
    · exact hibiscus_early (by omega : 7≤2^j-d) (by omega) link disc (pow_dvd_pow 2 early.le)
    exact hibiscus_once (by omega) (by omega) delta link disc floor ju ub nearby
  have strong : 4*2^u<q^2 := by omega
  let k := j+u+2-2*h
  have kg : 2*k=u+g := by unfold k g;omega
  have bg : 4*(j-h+1)+u=2*j+g := by unfold g;omega
  have sharp := fern_strict high hj lt res near
  have cap := gardenia_cap H odd sharp kg bg (by omega)
  obtain ⟨x,xp,S,ab⟩ := gardenia_initial big lt eq
  rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega] at ab
  exact gardenia_width S xp cap (ab.trans_lt sharp) strong (acacia_odd eq up) up (by omega) kg bg

#print axioms hibiscus_lower

end FiveSeedForest
