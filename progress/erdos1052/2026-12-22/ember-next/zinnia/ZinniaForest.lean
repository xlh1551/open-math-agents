import ZinniaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zinnia_cost (H : PeonyLower e d j h u q)
    (cut : YarrowCut j (2^j-d) v k n a b T C)
    (near : (2^j-d)*2^h≤2*2^j) (small : 2*q≤2^u) (range : YarrowRange e j h u s) :
    20*v≤e+14*u+s+4 := by
  obtain ⟨lo,hi,le⟩ := yarrow_bounds H cut near small
  by_cases wide : u+2*b<j
  · obtain ⟨y,div⟩ := (yarrow_div H cut).1
    obtain ⟨z,cert,rest⟩ := zinnia_norm H cut wide range.low small div
    have pos : 0<T := lt_of_lt_of_le (by positivity) cut.base
    have hy : y≤2^(u+2*a+2-b) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2^b by positivity)
      rw [←pow_add,Nat.add_sub_of_le lo.le,←div]
      exact (yarrow_low pos cut.cap small).le
    have hz : z≤2^(j-h+a+3-2*b) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2^(u+2*b) by positivity)
      rw [←pow_add,show u+2*b+(j-h+a+3-2*b)=u+(j-h)+a+3 by omega,←rest]
      exact (yarrow_rest cut.val pos cut.cap small (yarrow_limit H near)).le
    apply zinnia_arithmetic range cut.step lo hi wide rfl rfl
    by_cases same : y^2+q^2*z=4*2^u*z
    · exact Or.inr (zinnia_same_bound cert hy hz same)
    exact Or.inl (zinnia_diff_bound cert hy hz same)
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := range
  have := cut.step
  omega

theorem zinnia_forest (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1) :
    4*F.cost m+Nat.log 2 e≤e+15 ∨
    ∃u q, YarrowRange e F.width (F.cost m) u (Nat.log 2 e) ∧
      PeonyLower e F.value F.width (F.cost m) u q ∧ 2*q≤2^u ∧
      ∀p∈F.nodes,p≠m → 20*F.cost p≤e+14*u+Nat.log 2 e+4 := by
  by_cases ok : 4*F.cost m+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨u,q,range,H,small,near,cuts⟩ := yarrow_failure F mm least ep dvd (by omega)
  refine Or.inr ⟨u,q,range,H,small,?_⟩
  intro p pm ne
  obtain ⟨a,b,T,C,cut⟩ := cuts p pm ne
  exact zinnia_cost H cut near small range

theorem zinnia_height (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1)
    (pm : p∈F.nodes) (ne : p≠m)
    (high : e+14*(e-2*F.width)+Nat.log 2 e+4<20*F.cost p) :
    4*F.cost m+Nat.log 2 e≤e+15 := by
  apply (zinnia_forest F mm least ep dvd).resolve_right
  rintro ⟨u,q,range,_,_,bound⟩
  have := range.split
  have := bound p pm ne
  omega

#print axioms zinnia_cost
#print axioms zinnia_forest
#print axioms zinnia_height

end FiveSeedForest
