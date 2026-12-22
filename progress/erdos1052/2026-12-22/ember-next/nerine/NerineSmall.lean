import NerineMixed

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_no17 (res : e%6=1) (five : ¬5∣e) (hp : h.Prime) : e+4-4*h≠17 := by
  intro eq
  have dvd : 3∣h := by omega
  rcases (Nat.dvd_prime hp).mp dvd with eq|eq <;> omega

theorem nerine_small (pp : p.Prime) (sm : p^2<361) (fac : e=p^2) (res : e%6=1)
    (five : ¬5∣e) (oh : h%2=1) (ht : 4*h≤e+1) (hp : h.Prime)
    (mers : (2^h-1).Prime) : 25≤e+4-4*h := by
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : e%8=1 := by rw [fac];exact nerine_eight op
  have no17 := nerine_no17 res five hp
  by_contra! bad
  have gap : e+4-4*h=9 := by omega
  have small : p≤18 := by
    by_contra! hi
    have := Nat.pow_le_pow_left (show 19≤p by omega) 2
    omega
  have options : p=7 ∨ p=11 ∨ p=13 ∨ p=17 := by
    interval_cases p <;> norm_num at fac <;> omega
  have choices : h=11 ∨ h=29 ∨ h=41 ∨ h=71 := by
    rcases options with r|r|r|r <;> rw [r] at fac <;> omega
  have reject (l N : ℕ) (dv : l∣N) (lo : 1<l) (hi : l<N) (prime : Nat.Prime N) : False := by
    rcases (Nat.dvd_prime prime).mp dv with eq|eq <;> omega
  rcases choices with rfl|rfl|rfl|rfl
  · exact reject 23 (2^11-1) (by decide) (by decide) (by decide) mers
  · exact reject 233 (2^29-1) (by decide) (by decide) (by decide) mers
  · exact reject 13367 (2^41-1) (by decide) (by decide) (by decide) mers
  exact reject 228479 (2^71-1) (by decide) (by decide) (by decide) mers

#print axioms nerine_no17
#print axioms nerine_small

end FiveSeedForest
