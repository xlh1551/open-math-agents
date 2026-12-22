import AraliaRaw

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aralia_step (vp : 0<v) (xp : 0<x) (eq : p+1=2^v*x) :
    xyrisBits (p-1)+1=v+xyrisBits (x-1) := by
  have two := Nat.pow_le_pow_right (by decide : 0<2) vp
  have form : p-1=2^v*(x-1)+(2^v-2) := by
    rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right (2^v) xp
    omega
  have tail : xyrisBits (2^v-2)+1=v := by
    have dv := dvd_pow_self 2 vp.ne'
    have t := aralia_odd (show (2^v-1)%2=1 by omega)
    rw [aralia_ones,show 2^v-1-1=2^v-2 by omega] at t
    omega
  rw [form,aralia_join _ (show 2^v-2<2^v by omega)]
  omega

theorem aralia_nodes (F : NettleForest) (mm : m∈F.nodes) (single : ∀p∈F.leaves,p=m)
    (big : 1<F.value) : xyrisBits (F.value-1)+F.nodes.card=F.width := by
  have path := (nettle_path F mm single big).2
  have roots : F.roots={F.value} := by
    have nz : F.roots.Nonempty := by
      by_contra! nil
      simp [NettleForest.value,nil] at big
    obtain ⟨r,rm⟩ := nz
    have rmem : F.value∈F.roots := yarrow_root F mm single rm ▸ rm
    ext p
    rw [mem_singleton]
    exact ⟨yarrow_root F mm single,fun eq => eq.symm ▸ rmem⟩
  let w := fun x => xyrisBits (x-1)
  have localEq : ∀p∈F.nodes,w p+1=F.cost p+∑x∈F.kids p,w x := by
    intro p pm
    have step := F.expand p pm
    rcases Nat.eq_zero_or_pos (F.kids p).card with zero|pos
    · rw [card_eq_zero.mp zero,prod_empty] at step
      rw [card_eq_zero.mp zero,sum_empty]
      simpa only [Nat.sub_self,xyris_zero] using aralia_step (F.positive p pm) (by decide) step
    obtain ⟨x,kids⟩ := card_eq_one.mp (le_antisymm (path p pm) pos)
    rw [kids,prod_singleton] at step
    rw [kids,sum_singleton]
    have xm : x∈F.nodes := F.inside p pm (by simp [kids])
    exact aralia_step (F.positive p pm) (Nat.zero_lt_of_lt (F.large x xm)) step
  have all := sum_congr rfl localEq
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at all
  have tot := nettle_total F w
  rw [roots,sum_singleton] at tot
  change w F.value+F.nodes.card=∑p∈F.nodes,F.cost p
  omega

#print axioms aralia_step
#print axioms aralia_nodes

end FiveSeedForest
