import ThistleRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_prefix (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (large : 1<A) (size : A≤2^p)
    (space : 2*p+2≤n) :
    ∃ l z, 3≤l ∧ l+4≤p ∧ 2^l∣A-1 ∧ d-1=2^l*z ∧ Odd z := by
  have split := T.split
  have pp : 1≤p := by
    by_contra! small
    rw [show p=0 by omega,pow_zero] at size
    omega
  have ev : 8∣2^n*X := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3≤n)) _
  have am : A ≡ 1 [MOD 2^3] := by
    change A%8=1
    have := H.eight
    omega
  obtain ⟨l,b,lp,ob,ab⟩ := tamarisk_factor large am
  have lb := Nat.le_mul_of_pos_right (2^l) ob.pos
  have lt : l<p := by
    by_contra! high
    have := Nat.pow_le_pow_right (by decide : 0<2) high
    omega
  obtain ⟨c,hc⟩ := pow_dvd_pow 2 (show l+4≤n by omega)
  rw [pow_add,show (2:ℕ)^4=16 by decide] at hc
  let z := b+16*c*X
  have oz : Odd z := by
    unfold z
    rw [mul_assoc 16]
    have := Nat.odd_iff.mp ob
    exact Nat.odd_iff.mpr (by omega)
  have eq : d-1=2^l*z := by
    rw [split,ab,hc,show 1+2^l*b+2^l*16*c*X-1=2^l*b+2^l*16*c*X by omega]
    unfold z
    ring
  have lim : l+4≤p := by
    have bits := thistle_odd (thistle_strip H.legal eq) oz
    unfold z at bits
    rw [mul_assoc 16] at bits
    have ge := Nat.mul_le_mul_left (2^l) (show 15≤b by omega)
    by_contra! near
    have := Nat.pow_le_pow_right (by decide : 0<2) (show p≤l+3 by omega)
    rw [pow_add,show (2:ℕ)^3=8 by decide] at this
    omega
  exact ⟨l,z,lp,lim,⟨b,by omega⟩,eq,oz⟩

#print axioms thistle_prefix

end FiveSeedForest
