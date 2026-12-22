import HibiscusMulti

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_upper (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) (hi : e<2*F.width) :
    let u := elmDistance e (2*F.width)
    u^2<(2*e-u)*(e+4-4*F.cost m) := by
  by_cases single : ∀p∈F.leaves,p=m
  · exact (gardenia_wide F mm least odd dvd single hi).2
  push Not at single
  obtain ⟨p,pm,ne⟩ := single
  exact hibiscus_multi F mm least odd dvd hi pm ne

theorem hibiscus_forest (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1) :
    let u := elmDistance e (2*F.width)
    u^2+(2*e-u)*(4*F.cost m)<(2*e-u)*(e+4) := by
  intro u
  have main : u^2<(2*e-u)*(e+4-4*F.cost m) := by
    rcases le_or_gt (2*F.width) e with lo|hi
    · exact gardenia_narrow F mm least prime odd dvd lo
    exact hibiscus_upper F mm least odd dvd hi
  rw [Nat.mul_sub] at main
  omega

open FiveNoFive FiveSuccessorCatalog

theorem hibiscus_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let h := bayHeight d
    let u := elmDistance e (2*bayWidth d)
    u^2+(2*e-u)*(4*h)<(2*e-u)*(e+4) := by
  obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
  have := D.residue
  dsimp only
  rw [w,cost]
  exact hibiscus_forest F mm least prime (Nat.odd_iff.mpr (by omega)) (by rw [val];exact free.2.1)

#print axioms hibiscus_upper
#print axioms hibiscus_forest
#print axioms hibiscus_data

end FiveSeedForest
