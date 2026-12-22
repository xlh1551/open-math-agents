import CassiaLong

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

abbrev CassiaTrial (h k p : ℕ) :=
  if k=7 then h=53813 ∨ h=71741 ∨ h=109073
  else if k=6 then p%3=2 ∧ (2^(4*h-1)+1)%p=0
  else if k=5 then p%3=2 ∧ (4*h-1)%p=0
  else if k=4 then (4*h-1)%7=0
  else GardeniaTrial h k p

open FiveNoFive FiveSuccessorCatalog

theorem cassia_trial {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (eq : padicValNat 2 n=4*h-1)
    (hp : h.Prime) (m0 : (2^h-1).Prime) (m1 : (2*2^h-3).Prime) (m2 : (4*2^h-7).Prime)
    (test : CassiaTrial h k p) : False := by
  unfold CassiaTrial at test
  split at test
  · rcases test with rfl|rfl|rfl
    · exact cassia_short D eq
    · exact cassia_three D eq
    · exact cassia_long D eq
  split at test
  · rw [←eq] at test
    exact binary_divisor_residue D (Nat.dvd_of_mod_eq_zero test.2) test.1
  split at test
  · rw [←eq] at test
    exact cassia_index_residue D (Nat.dvd_of_mod_eq_zero test.2) test.1
  split at test
  · rw [←eq] at test
    exact reed_exclude (e:=padicValNat 2 n) (d:=d) ⟨n,S,D,free,rfl,fail⟩
      (Nat.dvd_of_mod_eq_zero test)
  rename_i ne
  have trial : GardeniaTrial h k p := by rw [GardeniaTrial,if_neg ne];exact test
  exact gardenia_trial trial (by rw [←eq];exact no_five_index D) hp m0 m1 m2

#print axioms cassia_trial

end FiveSeedForest
