import CamelliaCandidate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem camellia_prime (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let U := forest (ordinary n S) d
    let j := bayWidth d
    let h := bayHeight d
    let s := Nat.log 2 e
    4*h+s≤e+15 ∨
      (2*j<e ∧ 4*e<9*U.card^2 ∧ e<32*s*(j-h+2-U.card)^2 ∧
        ∀p∈U,p≠2^h-1 → 20*bayCost p≤e+14*(e-2*j)+s+4) := by
  intro e U j h s
  obtain ⟨F,m,nodes,val,cost,mm,least,_,w,ht,eq⟩ := camellia_decode D free
  have dv : F.value∣2^e+1 := by rw [val];exact free.2.1
  have ea : e.Prime := ep
  by_cases ok : 4*h+s≤e+15
  · exact Or.inl ok
  have no : ¬4*F.cost m+Nat.log 2 e≤e+15 := by rw [←ht];exact ok
  obtain ⟨_,many,few,_⟩ := (aralia_forest F mm least ea dv).resolve_left no
  obtain ⟨u,q,range,_,_,step⟩ := (zinnia_forest F mm least ea dv).resolve_left no
  have := range.split
  have := range.low
  right
  unfold U j h s
  rw [←nodes,w,←eq,ht,←cost]
  exact ⟨by omega,many,few,by rw [show e-2*F.width=u by omega];exact step⟩

theorem camellia_uniform (size : 32≤M) :
    (wattleBand M (5*Nat.log 2 M/2)).card^76≤2^760*M^75 ∧
    ∀(n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
      let e := padicValNat 2 n
      100*M<e → e≤200*M → e∉wattleBand M (5*Nat.log 2 M/2) → Nat.Prime e →
      e≤2*bayWidth d+4*Nat.log 2 M+2 → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  obtain ⟨card,all⟩ := wattle_uniform size
  refine ⟨card,?_⟩
  intro n S d D free e lo hi away ep band
  obtain ⟨F,m,_,val,_,mm,least,prime,w,h,_⟩ := camellia_decode D free
  rw [w] at band
  rw [h]
  exact all e lo hi away ep F prime (by rw [val];exact free.2.1) m mm least band

#print axioms camellia_prime
#print axioms camellia_uniform

end FiveSeedForest
