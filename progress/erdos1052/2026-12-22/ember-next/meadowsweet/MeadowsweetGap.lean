import MeadowsweetCenter

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem meadow_common (base : primorial y∣A) (hp : h.Prime) (gt : y<h)
    (big : 2≤b) (sm : b≤y) (link : h=A+b ∨ A=h+b) : False := by
  have pp := Nat.minFac_prime (by omega : b≠1)
  have db := Nat.minFac_dvd b
  have le := Nat.le_of_dvd (by omega : 0<b) db
  have dv := (pp.dvd_primorial_iff.mpr (le.trans sm)).trans base
  have hit : b.minFac∣h := by
    rcases link with r|l
    · rw [r];exact dvd_add dv db
    rw [l] at dv
    exact (Nat.dvd_add_left db).mp dv
  have := hp.eq_one_or_self_of_dvd b.minFac hit
  have := pp.two_le
  omega

theorem meadow_gap (c : MeadowCenter y A q) (hp : h.Prime)
    (lo : A≤h+y) (hi : h≤A+y) : h+1=A := by
  have size := meadow_size c
  have large := c.large
  have gt : y<h := by omega
  have base := (dvd_mul_left _ _).trans c.base
  by_cases right : A+2≤h
  · exact (meadow_common (b:=h-A) base hp gt (by omega) (by omega) (by omega)).elim
  by_cases left : h+2≤A
  · exact (meadow_common (b:=A-h) base hp gt (by omega) (by omega) (by omega)).elim
  have dv := (dvd_mul_right 16 _).trans c.base
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have nex := c.next
  have qlo := c.above
  have qhi := c.below
  by_contra bad
  rw [show A+1=h by omega] at nex
  have := hp.eq_one_or_self_of_dvd _ nex
  omega

#print axioms meadow_common
#print axioms meadow_gap

end FiveSeedForest
