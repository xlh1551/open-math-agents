import NarcissusShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem narcissus_top (big : 24≤u) : kerriaE (narcissusX u)<2^(4*narcissusY u+5) := by
  let y := narcissusY u
  let P := primorial y
  have low : u≤P := (narcissus_size big).trans le_primorial_self
  have sq := Nat.pow_le_pow_left (primorial_le_four_pow y) 2
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,show 2*(y*2)=4*y by omega] at sq
  have lt : kerriaE (narcissusX u)<32*P^2 := by
    have xp : narcissusX u≤5*P := by change 4*P+u≤5*P;omega
    have := Nat.pow_le_pow_left xp 2
    unfold kerriaE
    nlinarith
  change P^2≤2^(4*narcissusY u) at sq
  rw [pow_add]
  omega

theorem narcissus_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (big : 24≤u) (ev : 2∣u) (form : padicValNat 2 n=kerriaE (narcissusX u)) :
    4*bayHeight d+Nat.log 2 (kerriaE (narcissusX u))≤kerriaE (narcissusX u)+1 := by
  obtain ⟨base,res,size⟩ := narcissus_center big
  obtain ⟨lo,hi⟩ := narcissus_pair ev
  have ht := meadow_oneside D free base res size (form.le.trans hi)
  have pos : kerriaE (narcissusX u)≠0 := by unfold kerriaE;omega
  have lg := (Nat.log_lt_iff_lt_pow (by decide : 1<2) pos).mpr (narcissus_top big)
  omega

#print axioms narcissus_top
#print axioms narcissus_height

end FiveSeedForest
