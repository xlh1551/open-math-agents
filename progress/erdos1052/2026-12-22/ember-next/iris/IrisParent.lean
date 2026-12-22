import HibiscusCandidate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_node_five (F : NettleForest) (mm : m∈F.nodes)
    (single : ∀x∈F.leaves,x=m) (path : ∀x∈F.nodes,(F.kids x).card≤1)
    (prime : ∀x∈F.nodes,Nat.Prime x) (root : F.value%5=1)
    {p : ℕ} (pm : p∈F.nodes) : p%5=1 := by
  by_cases top : p∈F.roots
  · rwa [yarrow_root F mm single top]
  obtain ⟨z,zm,kid⟩ := mem_biUnion.mp (show p∈F.nodes.biUnion F.kids from
    by_contra fun no => top (mem_sdiff.mpr ⟨pm,no⟩))
  have pz := nettle_decrease F zm kid
  have hz := iris_node_five F mm single path prime root zm
  exact (wattle_back (yarrow_parent F path zm kid) (F.residue z zm) hz
    (F.residue p pm) ((violet_phase F prime path pm).imp_left And.left)).1
termination_by F.nodes.sup id-p
decreasing_by
  have le : z≤F.nodes.sup id := le_sup (f:=id) zm
  omega

theorem iris_parent (F : NettleForest) (mm : m∈F.nodes)
    (single : ∀x∈F.leaves,x=m) (path : ∀x∈F.nodes,(F.kids x).card≤1)
    (prime : ∀x∈F.nodes,Nat.Prime x) (root : F.value%5=1)
    (pm : p∈F.nodes) (eq : F.value+L=2^a*p) (small : L<2^a) (large : 0<L) :
    ∃z b T v : ℕ,z∈F.nodes ∧ z+1=2^v*p ∧ F.value+T=2^b*z ∧ T<2^b ∧
      2^a=2^v*2^b ∧ L=T+2^b ∧ v%4=1 := by
  have lo := F.large p pm
  have top : p∉F.roots := by
    intro root
    have same := yarrow_root F mm single root
    have az := gardenia_order (a:=0) (L:=0) lo (by rw [pow_zero,one_mul,add_zero,same]) eq small
    rw [show a=0 by omega,pow_zero] at small
    omega
  obtain ⟨z,zm,kid⟩ := mem_biUnion.mp (show p∈F.nodes.biUnion F.kids from
    by_contra fun no => top (mem_sdiff.mpr ⟨pm,no⟩))
  obtain ⟨b,T,link,lt,_⟩ := yarrow_prefix F mm single path zm
  have step := yarrow_parent F path zm kid
  have high := F.positive z zm
  have other : F.value+(T+2^b)=2^(b+F.cost z)*p := by
    rw [←add_assoc,link,pow_add,mul_assoc,←step,mul_add,mul_one]
  have low := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤b+F.cost z by omega)
  rw [pow_succ] at low
  have left := gardenia_order lo eq other (by omega)
  have right := gardenia_order lo other eq small
  have same : a=b+F.cost z := by omega
  rw [←same] at other
  have rem : L=T+2^b := by omega
  have phase := (wattle_back step (F.residue z zm) (iris_node_five F mm single path prime root zm)
    (F.residue p pm) ((violet_phase F prime path pm).imp_left And.left)).2
  exact ⟨z,b,T,F.cost z,zm,step,link,lt,by rw [same,add_comm,pow_add],rem,phase⟩

#print axioms iris_node_five
#print axioms iris_parent

end FiveSeedForest
