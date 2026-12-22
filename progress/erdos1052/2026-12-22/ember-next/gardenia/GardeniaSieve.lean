import GardeniaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_trial (ok : GardeniaTrial h k p) (five : ¬5∣4*h-1)
    (hp : Nat.Prime h) (m0 : Nat.Prime (2^h-1)) (m1 : Nat.Prime (2*2^h-3))
    (m2 : Nat.Prime (4*2^h-7)) : False := by
  have pr : Nat.Prime (gardeniaLabel h k) := by
    unfold gardeniaLabel
    split
    · exact m0
    split
    · exact m1
    split
    · exact m2
    exact hp
  unfold GardeniaTrial at ok
  split at ok
  · exact five (Nat.dvd_of_mod_eq_zero ok)
  obtain ⟨lo,lt,eq⟩ := ok
  have := pr.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero eq)
  omega

theorem gardenia_sieve (low : 8193≤h) (high : h≤16384) (ph : h%12=5)
    (five : ¬5∣4*h-1) (hp : Nat.Prime h)
    (m0 : Nat.Prime (2^h-1)) (m1 : Nat.Prime (2*2^h-3))
    (m2 : Nat.Prime (4*2^h-7)) : False := by
  let i := (h-8201)/12
  have row := gardenia_check gardenia_rows (show i<682 by unfold i;omega)
  unfold GardeniaRow at row
  rw [show 8201+12*i=h by unfold i;omega] at row
  exact gardenia_trial row five hp m0 m1 m2

#print axioms gardenia_trial
#print axioms gardenia_sieve

end FiveSeedForest
