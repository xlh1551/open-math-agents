import VerbenaResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def wallPrimes : List ℕ := [11,13,19,29,37]

def wallSafe (k y : ℕ) : Bool :=
  wallPrimes.all (fun p => decide (k+10<p) || !(y%p == 0))

theorem wall_prime (mem : p∈wallPrimes) (cut : p≤k+10) : VerbenaPrime p k := by
  simp [wallPrimes] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨by decide,by decide,cut,by decide +kernel⟩

theorem wall_safe (good : ∀ p, VerbenaPrime p k → 8*p≤e → ¬p∣y)
    (big : 65536≤e) : wallSafe k y=true := by
  apply List.all_eq_true.mpr
  intro p mem
  by_cases small : k+10<p
  · simp [small]
  have bound : 8*p≤e := by
    simp [wallPrimes] at mem
    omega
  have no : y%p≠0 := fun h => good p (wall_prime mem (by omega)) bound (Nat.dvd_of_mod_eq_zero h)
  simp [no]

#print axioms wall_prime
#print axioms wall_safe

end FiveSeedForest
