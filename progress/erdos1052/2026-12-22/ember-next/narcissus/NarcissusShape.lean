import NarcissusHalf

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def narcissusY (u : ℕ) : ℕ := (u*(u+1)+2)/4
def narcissusX (u : ℕ) : ℕ := 4*primorial (narcissusY u)+u
def narcissusA (u : ℕ) : ℕ := primorial (narcissusY u)*(4*primorial (narcissusY u)+2*u+1)

theorem narcissus_size (big : 24≤u) : u≤narcissusY u := by
  have le : 4*u≤u*(u+1) := by nlinarith
  unfold narcissusY
  omega

theorem narcissus_id (u : ℕ) :
    kerriaE (narcissusX u)=4*narcissusA u+u*(u+1)+1 := by
  unfold kerriaE narcissusX narcissusA
  ring

theorem narcissus_pair (ev : 2∣u) :
    4*narcissusA u+4*narcissusY u≤kerriaE (narcissusX u)+1 ∧
    kerriaE (narcissusX u)≤4*narcissusA u+4*narcissusY u+1 := by
  rw [narcissus_id]
  have := dvd_mul_of_dvd_left ev (u+1)
  unfold narcissusY
  omega

theorem narcissus_center (big : 24≤u) :
    primorial (narcissusY u)∣narcissusA u ∧ narcissusA u%4=2 ∧
    12*narcissusY u+60≤narcissusA u := by
  have le := narcissus_size big
  have b := le_primorial_self (n:=narcissusY u)
  have z := narcissus_even (by omega : 2≤narcissusY u)
  unfold narcissusA
  refine ⟨dvd_mul_right _ _,?_,?_⟩
  · rw [Nat.mul_mod,z]
    omega
  · nlinarith

#print axioms narcissus_size
#print axioms narcissus_id
#print axioms narcissus_pair
#print axioms narcissus_center

end FiveSeedForest
