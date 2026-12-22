import XyrisScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xyris_forest (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1) :
    4*F.cost m+Nat.log 2 e≤e+15 ∨
    (F.leaves={m} ∧ 2*F.width<e ∧ 2048≤e ∧
      1917*e+4096<4096*F.nodes.card*(F.nodes.card+1) ∧
      4*e<9*F.nodes.card^2 ∧
      ∃u q,PeonyLower e F.value F.width (F.cost m) u q ∧
        2*q≤2^u ∧ e≤4*2^u+q+4 ∧ 32*u<e ∧
        u^2<(2*e-u)*(Nat.log 2 e-10) ∧
        e+32≤2*F.nodes.card*(F.nodes.card+1)+2*u+3*Nat.log 2 e) := by
  by_cases ok : 4*F.cost m+Nat.log 2 e≤e+15
  · exact Or.inl ok
  right
  obtain ⟨single,u,q,H,low,partner⟩ := peony_exception F mm least ep dvd (by omega)
  have path : ∀p∈F.leaves,p=m := by simp [single]
  have odd := oleander_odd F mm least ep dvd
  have parity := Nat.odd_iff.mp odd
  have split := H.split
  have seven := nettle_seven F mm least (nettle_path F mm path H.big).1
  have gain := xyris_gain H (xyris_deficit F mm least path) seven (sage_single F mm least path)
  have bd := ulex_bound F mm least (Or.inl odd) dvd
  rw [show elmDistance e (2*F.width)=u by unfold elmDistance;omega] at bd
  have gap : u^2<(2*e-u)*(Nat.log 2 e-10) := bd.trans_le (Nat.mul_le_mul_left _ (by omega))
  have se := Nat.pow_log_le_self 2 ep.ne_zero
  obtain ⟨_,large,small⟩ := xyris_narrow gap se
  obtain ⟨raw,strong,simple⟩ := xyris_size gap se gain (by omega)
  exact ⟨single,by omega,large,strong,simple,u,q,H,low,partner,small,gap,raw⟩

theorem xyris_height (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (ep : e.Prime) (dvd : F.value∣2^e+1)
    (small : 9*F.nodes.card^2≤4*e) :
    4*F.cost m+Nat.log 2 e≤e+15 := by
  exact (xyris_forest F mm least ep dvd).resolve_right (fun bad => small.not_gt bad.2.2.2.2.1)

#print axioms xyris_forest
#print axioms xyris_height

end FiveSeedForest
