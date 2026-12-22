import FernInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_low_disc (up : 0<u) (big : 1<q)
    (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (disc : q^2≤2*2^u) :
    q≤18 ∧ 2^u≤9*q := by
  obtain ⟨H,lo,_,bh,am⟩ := fern_terminal up big eq (by omega)
  have le : 2*(H-1)^2≤H^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2*2^u)
    nlinarith only [am,Nat.mul_le_mul_right (H^2) disc]
  have hi : H≤3 := by
    have : H-1+1=H := by omega
    by_contra! high
    have Z := Nat.mul_le_mul (by omega : 3≤H-1) (by omega : 3≤H-1)
    rw [←this] at le
    rw [show H-1+1-1=H-1 by omega] at le
    nlinarith only [le,Z,show 3≤H-1 by omega]
  have bound : 2^u≤9*q := by
    have z := Nat.mul_le_mul_left q (Nat.pow_le_pow_left hi 2)
    nlinarith only [bh,z]
  exact ⟨by nlinarith only [disc,bound,big],bound⟩

theorem fern_eight (res : d%8=1) (eq : 2^u*D^2+1=d*q) (large : 3≤u) :
    q%8=1 := by
  have md : 8∣2^u*D^2 := dvd_mul_of_dvd_left (pow_dvd_pow 2 large) _
  have mod : (d*q)%8=1 := by rw [←eq];omega
  rwa [Nat.mul_mod,res,one_mul,Nat.mod_mod] at mod

theorem fern_lower_disc (H : PeonyLower e d a h u q) (odd : Odd e) (res : d%8=1) :
    2*2^u<q^2 := by
  have split := H.split
  have oe := Nat.odd_iff.mp odd
  have up : 0<u := by omega
  have eq : 2^u*elmDistance d (2^a)^2+1=d*q := by
    rw [show elmDistance d (2^a)=2^a-d by unfold elmDistance;have := H.below;omega]
    exact H.first
  have pos := Nat.odd_iff.mp (acacia_odd eq up)
  have big : 1<q := by
    by_contra! small
    rw [show q=1 by omega,mul_one] at eq
    by_cases high : 2≤u
    · obtain ⟨rfl,same⟩ := acacia_rigid H.big high eq
      have := H.below
      omega
    have ev := dvd_pow_self 2 (by have := H.high;have := H.ha;omega : a≠0)
    have link := H.first
    rw [show q=1 by omega,show u=1 by omega,pow_one,mul_one] at link
    have dif : (2^a-d)%2=1 := by have := H.below;omega
    have sq : (2^a-d)^2%2=1 := by rw [Nat.pow_mod,dif]
    omega
  by_contra! disc
  obtain ⟨hi,bound⟩ := fern_low_disc up big eq disc
  have small : u<8 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have large : 3≤u := by
    by_contra! low
    rw [show u=1 by omega] at disc
    nlinarith only [disc,show 3≤q by omega]
  have one := fern_eight res H.first large
  rcases (show q=9 ∨ q=17 by omega) with rfl|rfl <;> interval_cases u <;> omega

#print axioms fern_low_disc
#print axioms fern_eight
#print axioms fern_lower_disc

end FiveSeedForest
