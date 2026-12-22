import YarrowRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yarrow_failure (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1)
    (bad : e+15<4*F.cost m+Nat.log 2 e) :
    ∃u q, YarrowRange e F.width (F.cost m) u (Nat.log 2 e) ∧
      PeonyLower e F.value F.width (F.cost m) u q ∧ 2*q≤2^u ∧
      (2^F.width-F.value)*2^F.cost m≤2*2^F.width ∧
      ∀p∈F.nodes,p≠m → ∃a b T C,YarrowCut F.width (2^F.width-F.value) (F.cost p)
        (F.nodes.filter fun r => p≤r).card (F.nodes.filter fun r => r<p).card a b T C := by
  obtain ⟨single,lt,_,_,_,u,q,H,small,partner,_,gap,_⟩ :=
    (xyris_forest F mm least ep dvd).resolve_left bad.not_ge
  have bd := ulex_bound F mm least (Or.inr lt.le) dvd
  have ht : 4*F.cost m≤e+6 := by
    by_contra! high
    rw [show e+6-4*F.cost m=0 by omega,mul_zero] at bd
    omega
  have range := yarrow_range H small partner bad gap (Nat.pow_log_le_self 2 ep.ne_zero) ht
  have path : ∀x∈F.leaves,x=m := by simp [single]
  exact ⟨u,q,range,H,small,sage_single F mm least path,fun _ pm ne => yarrow_cut F mm path H pm ne⟩

theorem yarrow_forest (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1) :
    4*F.cost m+Nat.log 2 e≤e+15 ∨
    ∃u q, YarrowRange e F.width (F.cost m) u (Nat.log 2 e) ∧
      PeonyLower e F.value F.width (F.cost m) u q ∧ 2*q≤2^u ∧
      ∀p∈F.nodes,p≠m →
        3*F.cost p≤F.width-F.cost m+u+3 ∧ 12*F.cost p+4≤e+2*u+Nat.log 2 e ∧
        ∃a b T C,
                  let k := (F.nodes.filter fun r => p≤r).card
                  let n := (F.nodes.filter fun r => r<p).card
                  YarrowCut F.width (2^F.width-F.value) (F.cost p) k n a b T C ∧
                  2*b≤k*(k+1)+2*k*xyrisBits q ∧
                  2*(F.width-F.cost m-a)+10≤n*(n+1)+u+Nat.log 2 e := by
  by_cases ok : 4*F.cost m+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨u,q,range,H,small,near,cuts⟩ := yarrow_failure F mm least ep dvd (by omega)
  refine Or.inr ⟨u,q,range,H,small,?_⟩
  intro p pm ne
  obtain ⟨a,b,T,C,cut⟩ := cuts p pm ne
  obtain ⟨lo,hi,le⟩ := yarrow_bounds H cut near small
  obtain ⟨first,second⟩ := yarrow_cost range cut.step lo hi le
  refine ⟨first,second,a,b,T,C,cut,yarrow_front H cut,?_⟩
  have := yarrow_back H cut near small
  have := range.fail
  have := range.split
  have := cut.pos
  omega

#print axioms yarrow_failure
#print axioms yarrow_forest

end FiveSeedForest
