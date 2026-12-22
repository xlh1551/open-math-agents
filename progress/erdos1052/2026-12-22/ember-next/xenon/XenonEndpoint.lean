import XenonEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xenon_endpoint {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    e+1=4*h → u≤Nat.log 2 e+4 →
      4*h+Nat.log 2 e≤e+15 ∨
      (e%128=83 ∧ d%256=241 ∧
       ((e%240=211 ∧ u%8=1) ∨ (e%240=163 ∧ u%8=3))) := by
  intro e j h u edge short
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,q,k,W⟩ := (xenon_witness D free ep).resolve_left ok
  have r : e%240=163 ∨ e%240=211 :=
    (((iris_candidate D free).resolve_left ok).2.2.2.2.2.2 edge).2.2.2
  have small := xenon_small W ep D.residue short
  have ek : k=6 := by omega
  subst k
  obtain ⟨b,_,c⟩ := xenon_edge W (by omega)
  exact Or.inr ⟨b,c,by omega⟩

#print axioms xenon_endpoint

end FiveSeedForest
