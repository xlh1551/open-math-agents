import NettleForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable (F : NettleForest)

noncomputable def nettleSum (F : NettleForest) (w : ℕ → ℕ) (p : ℕ) : ℕ :=
  w p + ∑x∈F.kids p, if _h : x<p then nettleSum F w x else 0
termination_by p

theorem nettle_sum (w : ℕ → ℕ) (hp : p∈F.nodes) :
    nettleSum F w p=w p+∑x∈F.kids p,nettleSum F w x := by
  rw [nettleSum]
  congr 1
  exact sum_congr rfl fun x hx => dif_pos (nettle_decrease F hp hx)

theorem nettle_roots (w : ℕ → ℕ) :
    (∑p∈F.roots,nettleSum F w p)=∑p∈F.nodes,w p := by
  have eq := sum_congr (s₁:=F.nodes) rfl (fun _ hp => nettle_sum F w hp)
  rw [sum_add_distrib] at eq
  exact Nat.add_right_cancel ((nettle_total F (nettleSum F w)).trans eq)

def nettleCost (W : Finset ℕ) (p : ℕ) := if p∈W then 1 else F.cost p

theorem nettle_tree {W : Finset ℕ} (deep : ∀p∈W,2^h∣p+1) (hp : p∈F.nodes) :
    ∃z : ℤ,Int.ModEq ((2^h:ℕ):ℤ) (p:ℤ) z ∧
      z.natAbs<2^nettleSum F (nettleCost F W) p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [nettle_sum F _ hp]
    by_cases inside : p∈W
    · refine ⟨-1,?_,?_⟩
      · apply Int.modEq_iff_dvd.mpr
        have dv : ((2^h:ℕ):ℤ)∣((p+1:ℕ):ℤ) := by exact_mod_cast deep p inside
        rw [Nat.cast_add,Nat.cast_one] at dv
        rw [show (-1:ℤ)-(p:ℤ)=-((p:ℤ)+1) by ring]
        exact dvd_neg.mpr dv
      rw [Int.natAbs_neg,Int.natAbs_one,show nettleCost F W p=1 by simp [nettleCost,inside]]
      exact one_lt_pow₀ (by decide) (by omega)
    obtain ⟨r,hit,cap⟩ := nettle_product (h:=h) (b:=nettleSum F (nettleCost F W))
      (F.kids p) (fun y hy => ih y (nettle_decrease F hp hy) (F.inside p hp hy))
    have eq : (p:ℤ)=((2^F.cost p:ℕ):ℤ)*((∏z∈F.kids p,z:ℕ):ℤ)-1 := by
      rw [←Nat.cast_mul,←F.expand p hp,Nat.cast_add,Nat.cast_one];ring
    refine ⟨((2^F.cost p:ℕ):ℤ)*r-1,?_,?_⟩
    · rw [eq]
      exact (hit.mul_left _).sub (Int.ModEq.refl 1)
    rw [show nettleCost F W p=F.cost p by simp [nettleCost,inside]]
    exact nettle_branch (Nat.pow_le_pow_right (by decide : 0<2) (F.positive p hp))
      (cap.imp_left And.right)

theorem nettle_forest {W : Finset ℕ} (deep : ∀p∈W,2^h∣p+1) (big : 1<F.value) :
    ∃z : ℤ,Int.ModEq ((2^h:ℕ):ℤ) (F.value:ℤ) z ∧
      z.natAbs<2^(∑p∈F.nodes,nettleCost F W p) := by
  obtain ⟨z,hit,cap⟩ := nettle_product (h:=h) (b:=nettleSum F (nettleCost F W)) F.roots
    (fun _ hp => nettle_tree F deep (mem_sdiff.mp hp).1)
  rw [nettle_roots] at cap
  exact ⟨z,hit,cap.resolve_left (fun h => by simp [NettleForest.value,h.1] at big)⟩

theorem nettle_split {W : Finset ℕ} (sub : W⊆F.nodes) :
    (∑p∈F.nodes,nettleCost F W p)+(∑p∈W,F.cost p)=F.width+W.card := by
  have fil : F.nodes.filter (fun p => p∈W)=W := by
    ext p
    exact mem_filter.trans ⟨And.right,fun m => ⟨sub m,m⟩⟩
  have key : (∑p∈F.nodes,if p∈W then 1 else 0)=W.card := by
    rw [←sum_filter,fil,sum_const,smul_eq_mul,mul_one]
  rw [←key,NettleForest.width]
  conv_lhs =>
    rhs
    rw [←fil,sum_filter]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases m : p∈W <;> simp [nettleCost,m,add_comm]

#print axioms nettle_sum
#print axioms nettle_roots
#print axioms nettle_tree
#print axioms nettle_forest
#print axioms nettle_split

end FiveSeedForest
