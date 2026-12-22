import GardeniaSieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_order (lo : 1<p) (one : d+L=2^a*p)
    (two : d+T=2^b*p) (small : T<2^b) : b≤a := by
  by_contra! bad
  have pw := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤b from bad)
  rw [pow_succ] at pw
  have dif := Nat.mul_le_mul_right p pw
  have rest := Nat.mul_le_mul_left (2^b) (show 2≤p from lo)
  nlinarith only [one,two,dif,rest,small,Nat.zero_le L]

theorem gardenia_parent (F : NettleForest) (mm : m∈F.nodes)
    (single : ∀x∈F.leaves,x=m) (path : ∀x∈F.nodes,(F.kids x).card≤1)
    (pm : p∈F.nodes) (eq : F.value+L=2^a*p) (small : L<2^a) (large : 2^a≤2*L) :
    ∃z b T : ℕ,z∈F.nodes ∧ z+1=2*p ∧ F.value+T=2^b*z ∧ T<2^b ∧
      2^a=2*2^b ∧ L=T+2^b := by
  have lo := F.large p pm
  have top : p∉F.roots := by
    intro root
    have same := yarrow_root F mm single root
    have az := gardenia_order (a:=0) (L:=0) lo (by rw [pow_zero,one_mul,add_zero,same]) eq small
    rw [show a=0 by omega,pow_zero] at large small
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
  have cost : F.cost z=1 := by
    by_contra ne
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (show b+2≤a by omega)
    rw [pow_add] at bound
    omega
  rw [cost,pow_one] at step
  exact ⟨z,b,T,zm,step,link,lt,by rw [same,cost,pow_succ'],rem⟩

#print axioms gardenia_order
#print axioms gardenia_parent

end FiveSeedForest
