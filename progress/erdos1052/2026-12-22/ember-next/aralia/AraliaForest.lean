import AraliaFields

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aralia_forest (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1) :
    4*F.cost m+Nat.log 2 e≤e+15 ∨
    (F.leaves={m} ∧ 4*e<9*F.nodes.card^2 ∧
      e<32*Nat.log 2 e*(F.width-F.cost m+2-F.nodes.card)^2 ∧
      ∃u q l f r,YarrowRange e F.width (F.cost m) u (Nat.log 2 e) ∧
        PeonyLower e F.value F.width (F.cost m) u q ∧
        u^2<(2*e-u)*(Nat.log 2 e-10) ∧ l=F.width-F.cost m+1 ∧
        F.width+f=u+2*l ∧ r=xyrisBits (2^l-(2^F.width-F.value)) ∧
        F.nodes.card+r=l+1 ∧ l≤2*f+3+(f+3)*r+2*r^2) := by
  by_cases ok : 4*F.cost m+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨single,_,_,_,many,u,q,H,small,_,_,gap,_⟩ :=
    (xyris_forest F mm least ep dvd).resolve_left ok
  have path : ∀p∈F.leaves,p=m := by simp [single]
  have odd := nettle_odd F (nettle_path F mm path H.big).1
  have near := sage_single F mm least path
  obtain ⟨v,_,range,_⟩ := yarrow_failure F mm least ep dvd (by omega)
  have same : v=u := by have := H.split;have := range.split;omega
  subst v
  let l := F.width-F.cost m+1
  have fields := aralia_fields H small near odd range (show l=F.width-F.cost m+1 from rfl)
  have cnt := aralia_nodes F mm path H.big
  have lj : l≤F.width := by unfold l;have := H.high;have := H.ha;omega
  have bridge := aralia_complement fields lj H.below cnt
  have raw := aralia_raw fields
  have bd := aralia_scale range gap rfl fields.width raw
  refine Or.inr ⟨single,many,?_,u,q,l,_,_,range,H,gap,rfl,fields.width,rfl,bridge,raw⟩
  have link : F.width-F.cost m+2-F.nodes.card=xyrisBits (2^l-(2^F.width-F.value)) := by
    unfold l at *
    omega
  rw [link];exact bd

theorem aralia_height (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1)
    (test : 9*F.nodes.card^2≤4*e ∨
      32*Nat.log 2 e*(F.width-F.cost m+2-F.nodes.card)^2≤e) :
    4*F.cost m+Nat.log 2 e≤e+15 := by
  apply (aralia_forest F mm least ep dvd).resolve_right
  rintro ⟨_,lo,hi,_⟩
  exact test.elim lo.not_ge hi.not_ge

#print axioms aralia_forest
#print axioms aralia_height

end FiveSeedForest
