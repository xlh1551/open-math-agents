import YuccaMiddle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem yucca_edge_case {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (edge : padicValNat 2 n+1=4*bayHeight d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := e-2*j
    2*j<e ∧ u%2=1 ∧ ∃ q, YuccaInput u ((u+3)/2) d q := by
  intro e j u
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have no := Nat.not_le.mpr bad
  obtain ⟨dp,path,dv⟩ := (camellia_residue D free).resolve_left no
  have legal := wattle_ivy path
  have eight := (jade_small_mod dv dp.pos).2.2
  have width := ((gardenia_data D free).resolve_left no).2.1
  obtain ⟨side,q,H,cap,_⟩ := iris_equality D free bad edge
  have split : 2*j<e := side
  have rewrite : elmDistance (padicValNat 2 n) (2*bayWidth d)=u := by
    change elmDistance e (2*j)=e-2*j
    unfold elmDistance
    omega
  rw [rewrite] at H cap width
  obtain ⟨lo,bound⟩ := yucca_edge_cap H odd legal cap
  have key : e=2*j+u := H.split
  exact ⟨side,by omega,q,yucca_input H odd legal eight (by omega) (by omega) (by omega) bound⟩

#print axioms yucca_edge_case

end FiveSeedForest
