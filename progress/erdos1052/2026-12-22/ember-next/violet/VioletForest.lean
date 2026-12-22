import VioletScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem violet_forest (size : 32≤M) (lo : 100*M<e) (hi : e≤200*M)
    (away : e∉violetBand M) (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1) :
    4*F.cost m+Nat.log 2 e≤e+15 ∨
    (F.leaves={m} ∧ 2*F.width<e ∧ e<3*F.width ∧
      ∃u q,PeonyLower e F.value F.width (F.cost m) u q ∧
        2*q≤2^u ∧ e≤4*2^u+q+4 ∧ 2^(2*Nat.log 2 M)≤q ∧
        4*F.cost m+4*Nat.log 2 M≤e+u+4 ∧ 3*Nat.log 2 M+4≤u ∧
        u^2<(2*e-u)*(Nat.log 2 e-10)) := by
  by_cases ok : 4*F.cost m+Nat.log 2 e≤e+15
  · exact Or.inl ok
  right
  obtain ⟨single,u,q,H,low,partner⟩ := peony_exception F mm least ep dvd (by omega)
  have path : ∀p∈F.leaves,p=m := by simp [single]
  have odd := oleander_odd F mm least ep dvd
  have parity := Nat.odd_iff.mp odd
  have split := H.split
  have up : 0<u := by omega
  have lt : 2*F.width<e := by omega
  have se := Nat.pow_log_le_self 2 ep.ne_zero
  have last : e<3*F.width := by
    by_contra! far
    have := nettle_log_multi (peony_third H far) se
    omega
  have legal := violet_path F prime mm path H.big odd dvd
  have seven := nettle_seven F mm least (nettle_path F mm path H.big).1
  have cap := violet_cap H seven (sage_single F mm least path)
  obtain ⟨qlo,gain,bottom⟩ := violet_gap H lo hi away size legal low cap up (by omega)
  refine ⟨single,lt,last,u,q,H,low,partner,qlo,gain,bottom,?_⟩
  have bound := ulex_bound F mm least (Or.inl odd) dvd
  rw [show elmDistance e (2*F.width)=u by unfold elmDistance;omega] at bound
  exact bound.trans_le (Nat.mul_le_mul_left _ (by omega))

theorem violet_uniform (size : 32≤M) :
    (violetBand M).card^16≤2^96*M^15 ∧
    ∀e,100*M<e → e≤200*M → e∉violetBand M → Nat.Prime e →
    ∀(F : NettleForest), (∀x∈F.nodes,Nat.Prime x) → F.value∣2^e+1 →
    ∀m∈F.nodes,(∀p∈F.nodes,m≤p) → e≤2*F.width+3*Nat.log 2 M+3 →
      4*F.cost m+Nat.log 2 e≤e+15 := by
  refine ⟨violet_card (by omega) (by have := violet_room size;omega),?_⟩
  intro e lo hi away ep F prime dvd m mm least band
  rcases violet_forest size lo hi away F prime mm least ep dvd with ok|bad
  · exact ok
  obtain ⟨_,_,_,u,q,H,_,_,_,_,bottom,_⟩ := bad
  have := H.split
  omega

#print axioms violet_forest
#print axioms violet_uniform

end FiveSeedForest
