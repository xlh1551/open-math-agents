import XenonPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xenon_short {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let s := Nat.log 2 e
    u≤s+6 → 4*h+s≤e+15 ∨
      (s+3≤u ∧ xenonK e u≤68 ∧
       ∀ w≤(u+3)/2, ∃ z∈ivyBase (w+3), z%8=0 ∧
         3*(z+1) ≡ 1+(z+1)*(e*xenonK e u) [MOD 2^w]) := by
  intro e j h u s short
  by_cases ok : 4*h+s≤e+15
  · exact Or.inl ok
  obtain ⟨_,q,k,W⟩ := (xenon_witness D free ep).resolve_left ok
  obtain ⟨eq,cap⟩ := xenon_unique W ep.pos short
  have bd : 96*e≤17*2^u := ((jade_prime D free ep).resolve_left ok).2.1
  have lo := jade_log (u:=u) (k:=2) (show 0<e from ep.pos) (by omega)
  refine Or.inr ⟨by unfold s;omega,eq ▸ cap,?_⟩
  intro w le
  rw [show xenonK e u=k from eq.symm]
  exact xenon_prefix W le

#print axioms xenon_short

end FiveSeedForest
