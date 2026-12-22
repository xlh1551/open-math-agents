import NettleSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- The finite branch data used below. A node is labelled by its natural number. -/
structure NettleForest where
  nodes : Finset ℕ
  kids : ℕ → Finset ℕ
  cost : ℕ → ℕ
  inside : ∀p∈nodes,kids p⊆nodes
  disjoint : (nodes : Set ℕ).PairwiseDisjoint kids
  large : ∀p∈nodes,1<p
  residue : ∀p∈nodes,p%3=1
  positive : ∀p∈nodes,0<cost p
  expand : ∀p∈nodes,p+1=2^cost p*(∏x∈kids p,x)

variable (F : NettleForest)

def NettleForest.roots := F.nodes \ F.nodes.biUnion F.kids
def NettleForest.leaves := F.nodes.filter fun p => F.kids p=∅
def NettleForest.width := ∑p∈F.nodes,F.cost p
def NettleForest.value := ∏p∈F.roots,p

theorem nettle_inside : F.nodes.biUnion F.kids⊆F.nodes := by
  intro x hx
  obtain ⟨p,hp,child⟩ := mem_biUnion.mp hx
  exact F.inside p hp child

theorem nettle_child (hp : p∈F.nodes) (hx : x∈F.kids p) : 2*x≤p+1 := by
  have dv := dvd_prod_of_mem (fun i : ℕ => i) hx
  have pos : 0<∏i∈F.kids p,i := prod_pos fun i hi =>
    Nat.zero_lt_of_lt (F.large i (F.inside p hp hi))
  rw [F.expand p hp]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (F.positive p hp))
    (Nat.le_of_dvd pos dv)

theorem nettle_decrease (hp : p∈F.nodes) (hx : x∈F.kids p) : x<p := by
  have := nettle_child F hp hx
  have := F.large p hp
  omega

theorem nettle_odd (hp : p∈F.nodes) : p%2=1 := by
  have := dvd_mul_of_dvd_left (dvd_pow_self 2 (F.positive p hp).ne') (∏x∈F.kids p,x)
  rw [←F.expand p hp] at this
  omega

theorem nettle_leaf (hp : p∈F.leaves) :
    p+1=2^F.cost p ∧ 3≤F.cost p ∧ Odd (F.cost p) := by
  obtain ⟨pm,nil⟩ := mem_filter.mp hp
  have eq : p+1=2^F.cost p := by rw [F.expand p pm,nil,prod_empty,mul_one]
  have res := F.residue p pm
  have odd : Odd (F.cost p) := by
    rcases Nat.even_or_odd (F.cost p) with ⟨i,hi⟩|ho
    · have hit : (2:ℕ)^F.cost p ≡ 1 [MOD 3] := by
        rw [hi,←two_mul,pow_mul]
        simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow i
      rw [←eq] at hit
      change (p+1)%3=1%3 at hit
      omega
    exact ho
  have big : 3≤F.cost p := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0<2) (show F.cost p≤2 by omega)
    have := F.large p pm
    omega
  exact ⟨eq,big,odd⟩

theorem nettle_least (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) : m∈F.leaves := by
  refine mem_filter.mpr ⟨mm,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro p hp
  exact (nettle_decrease F mm hp).not_ge (least p (F.inside m mm hp))

theorem nettle_total (w : ℕ → ℕ) :
    (∑p∈F.roots,w p)+(∑p∈F.nodes,∑x∈F.kids p,w x)=∑p∈F.nodes,w p := by
  rw [←sum_biUnion F.disjoint]
  exact sum_sdiff (nettle_inside F)

theorem nettle_count : F.roots.card+(∑p∈F.nodes,(F.kids p).card)=F.nodes.card := by
  simpa using nettle_total F (fun _ => 1)

#print axioms nettle_inside
#print axioms nettle_child
#print axioms nettle_decrease
#print axioms nettle_odd
#print axioms nettle_leaf
#print axioms nettle_least
#print axioms nettle_total
#print axioms nettle_count

end FiveSeedForest
