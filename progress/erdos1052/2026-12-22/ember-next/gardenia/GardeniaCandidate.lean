import GardeniaFailure

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem gardenia_candidate (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let h := bayHeight d
    let j := bayWidth d
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    let s := Nat.log 2 e
    4*h+s≤e+15 ∨
      (32768≤e ∧ 74*u<e ∧ u^2<(2*e-u)*g ∧ u^2<(2*e-u)*(s-12) ∧
       (e<2*j → u≤g+2) ∧ 3≤g ∧ g≤s-12 ∧ g%3≠2 ∧ (s≤18 → e+1=4*h)) := by
  intro e h j u g s
  by_cases ok : 4*h+s≤e+15
  · exact Or.inl ok
  obtain ⟨F,m,_,val,_,mm,least,prime,w,ht,_⟩ := camellia_decode D free
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have dv : F.value∣2^e+1 := by rw [val];exact free.2.1
  have bad : e+15<4*F.cost m+Nat.log 2 e := by rw [←ht];exact Nat.lt_of_not_ge ok
  have main := gardenia_failure F mm least prime odd dv bad
  dsimp only at main
  rw [←ht,←w] at main
  have height : 4*h≤e+1 := fern_candidate D free
  have large : 32768≤e := main.1
  have lg : s≤e := Nat.log_le_self _ _
  have hp : h.Prime := (camellia_leaf D free).2.1
  have h3 : ¬3∣h := by
    intro dvh
    have := hp.eq_one_or_self_of_dvd 3 dvh
    omega
  right
  refine ⟨large,main.2.1,main.2.2.1,main.2.2.2.1,main.2.2.2.2,?_⟩
  unfold g
  omega

#print axioms gardenia_candidate

end FiveSeedForest
