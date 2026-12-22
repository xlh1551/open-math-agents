import CamelliaBalance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem camellia_decode (D : Data n S) (free : CamelliaFree n S d) :
    ∃(F : NettleForest) (m : ℕ), F.nodes=forest (ordinary n S) d ∧ F.value=d ∧
      F.cost=bayCost ∧ m∈F.nodes ∧ (∀p∈F.nodes,m≤p) ∧
      (∀p∈F.nodes,Nat.Prime p) ∧ bayWidth d=F.width ∧ bayHeight d=F.cost m ∧
      m=2^bayHeight d-1 := by
  have bal : BayBalance (forest (ordinary n S) d) (charge (forest (ordinary n S) d) 2) d :=
    camellia_balance D free
  obtain ⟨F,m,nodes,val,cost,_,mm,least,w,h⟩ := bay_decode bal free.1
  have prime : ∀p∈F.nodes,Nat.Prime p := by rw [nodes];exact bal.prime
  refine ⟨F,m,nodes,val,cost,mm,least,prime,w,h,?_⟩
  rw [h,←(nettle_leaf F (nettle_least F mm least)).1,Nat.add_sub_cancel]

theorem camellia_leaf (D : Data n S) (free : CamelliaFree n S d) :
    (2^bayHeight d-1).Prime ∧ (bayHeight d).Prime ∧ Odd (bayHeight d) := by
  obtain ⟨F,m,_,_,_,mm,least,prime,_,h,eq⟩ := camellia_decode D free
  obtain ⟨step,big,odd⟩ := nettle_leaf F (nettle_least F mm least)
  rw [←eq,h]
  refine ⟨prime m mm,?_,odd⟩
  by_contra composite
  obtain ⟨r,rv,lo,hi⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2≤F.cost m) composite
  have divides := Nat.pow_sub_one_dvd_pow_sub_one 2 rv
  rw [←step,Nat.add_sub_cancel] at divides
  have smaller := (Nat.pow_lt_pow_iff_right (by decide : 1< (2:ℕ))).mpr hi
  have larger := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤r by omega)
  rcases (Nat.dvd_prime (prime m mm)).mp divides with one | all <;> omega

#print axioms camellia_decode
#print axioms camellia_leaf

end FiveSeedForest
