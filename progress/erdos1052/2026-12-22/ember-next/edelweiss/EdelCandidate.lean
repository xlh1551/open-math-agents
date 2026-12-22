import EdelForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem edel_candidate (D : Data n S) (free : CamelliaFree n S d)
    (size : 32≤M) (lo : 100*M<padicValNat 2 n) (hi : padicValNat 2 n≤200*M)
    (away : padicValNat 2 n∉edelBand M t) (room : 2*t≤M) (wide : 3*Nat.log 2 M≤t) :
    let e := padicValNat 2 n
    let U := forest (ordinary n S) d
    let j := bayWidth d
    let h := bayHeight d
    let s := Nat.log 2 e
    4*h+s≤e+15 ∨
      (2*j+2*t+4≤e+Nat.log 2 M ∧
        (e-2*j)^2<(2*e-(e-2*j))*(s-10) ∧
        4*e<9*U.card^2 ∧ e<32*s*(j-h+2-U.card)^2 ∧
        ∀p∈U,p≠2^h-1 → 20*bayCost p≤e+14*(e-2*j)+s+4) := by
  intro e U j h s
  obtain ⟨F,m,nodes,val,cost,mm,least,prime,w,ht,eq⟩ := camellia_decode D free
  have dv : F.value∣2^e+1 := by rw [val];exact free.2.1
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  unfold U j h s
  rw [←nodes,w,←eq,ht,←cost]
  exact edel_forest size lo hi away room wide F prime mm least odd dv

theorem edel_concrete (size : 32≤M) :
    (edelBand M (3*Nat.log 2 M)).card^10≤2^230*M^9 ∧
    ∀(n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
      let e := padicValNat 2 n
      100*M<e → e≤200*M → e∉edelBand M (3*Nat.log 2 M) →
      e≤2*bayWidth d+5*Nat.log 2 M+3 → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  refine ⟨edel_card_five size,?_⟩
  intro n S d D free e lo hi away band
  have ans := edel_candidate D free size lo hi away (by have := edel_room size;omega) le_rfl
  dsimp only at ans
  exact ans.resolve_right (fun bad => by have := bad.1;unfold e at band;omega)

theorem edel_wide (size : 32≤M) :
    (edelBand M (13*Nat.log 2 M/4)).card^40≤2^920*M^39 ∧
    ∀(n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
      let e := padicValNat 2 n
      100*M<e → e≤200*M → e∉edelBand M (13*Nat.log 2 M/4) →
      e≤2*bayWidth d+11*Nat.log 2 M/2+2 → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  refine ⟨edel_card_wide size,?_⟩
  intro n S d D free e lo hi away band
  have ans := edel_candidate D free size lo hi away (edel_room size) (by omega)
  dsimp only at ans
  exact ans.resolve_right (fun bad => by have := bad.1;unfold e at band;omega)

#print axioms edel_candidate
#print axioms edel_concrete
#print axioms edel_wide

end FiveSeedForest
