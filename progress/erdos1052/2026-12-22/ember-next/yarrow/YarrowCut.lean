import YarrowPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- A cut after an internal node. The two bit counts are bounded by the
numbers of nodes above and below the cut, respectively. -/
structure YarrowCut (j D v k n a b T C : ℕ) : Prop where
  step : b=a+v
  pos : a<b
  width : b<j
  val : D=2^b*C+T
  base : 2^a≤T
  cap : T<2^(a+1)
  odd : C%2=1
  front : xyrisBits T≤k
  back : xyrisBits C≤n

theorem yarrow_cut (F : NettleForest) (mm : m∈F.nodes)
    (single : ∀x∈F.leaves,x=m) (H : PeonyLower e F.value F.width h u q)
    (pm : p∈F.nodes) (ne : p≠m) :
    ∃a b T C,YarrowCut F.width (2^F.width-F.value) (F.cost p)
      (F.nodes.filter fun r => p≤r).card (F.nodes.filter fun r => r<p).card a b T C := by
  have path := (nettle_path F mm single H.big).2
  obtain ⟨a,L,eq,lt,bits⟩ := yarrow_prefix F mm single path pm
  obtain ⟨x,kid⟩ := nonempty_iff_ne_empty.mpr
    (show F.kids p≠∅ from fun bad => ne (single p (mem_filter.mpr ⟨pm,bad⟩)))
  have step := yarrow_parent F path pm kid
  have xm := F.inside p pm kid
  have xp := nettle_decrease F pm kid
  have big := F.large x xm
  let b := a+F.cost p
  let T := L+2^a
  have ab : a<b := Nat.lt_add_of_pos_right (F.positive p pm)
  have cap : T<2^(a+1) := by unfold T;rw [pow_succ];omega
  have small := cap.trans_le (Nat.pow_le_pow_right (by decide : 0<2) ab)
  have cut : F.value+T=2^b*x := by
    unfold b T
    rw [←add_assoc,eq,pow_add,mul_assoc,←step,mul_add,mul_one]
  have lo := H.below
  have near := H.near
  have bj : b<F.width := by
    have := Nat.mul_le_mul_left (2^b) (show 2≤x by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have shift : 2^b*2^(F.width-b)=2^F.width := by rw [←pow_add,Nat.add_sub_of_le bj.le]
  have xl : x≤2^(F.width-b) := by
    by_contra! bad
    have le := Nat.mul_le_mul_left (2^b) (show 2^(F.width-b)+1≤x from
      Nat.succ_le_of_lt bad)
    rw [mul_add,mul_one,shift] at le
    omega
  have xn : 2^(F.width-b)<2*x := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^b))
    rw [mul_left_comm (2^b) 2]
    omega
  refine ⟨a,b,T,2^(F.width-b)-x,rfl,ab,bj,?_,Nat.le_add_left _ _,cap,?_,?_,?_⟩
  · have := Nat.mul_le_mul_left (2^b) xl
    rw [Nat.mul_sub];omega
  · have dv := dvd_pow_self 2 (show F.width-b≠0 by omega)
    have := nettle_odd F xm
    omega
  · have sub : (F.nodes.filter fun r => p<r) ⊂ (F.nodes.filter fun r => p≤r) := by
      refine ⟨fun y hy => ?_,fun sup => ?_⟩
      · obtain ⟨ym,yl⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨ym,yl.le⟩
      exact (lt_irrefl p) (mem_filter.mp (sup (mem_filter.mpr ⟨pm,le_rfl⟩))).2
    have one : xyrisBits (2^a)≤1 := by
      simpa only [mul_one] using
        (show xyrisBits (2^a*1)≤1 by rw [xyris_pow];exact xyris_upper (k:=1) (by decide))
    have := card_lt_card sub
    have := xyris_add L (2^a)
    unfold T
    omega
  · apply (xyris_nodes F path xm xl xn).trans
    apply card_le_card
    intro y hy
    obtain ⟨ym,yl⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ym,yl.trans_lt xp⟩

#print axioms yarrow_cut

end FiveSeedForest
