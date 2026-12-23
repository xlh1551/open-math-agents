import BoroniaPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def cmsEnd (l w t k n : ℕ) : Bool :=
  xanEnd l w t k n && ((4*l+k+t)%6 == 0)

def cmsNode (l w t k p n : ℕ) : Bool :=
  xanNode l w t k p n &&
    (decide (k+1≠t) || endiveSuffix n (endiveDiff (2^t+n) (2^w+1)))

theorem cms_end (bad : PoppyBad e d) (H : EndiveRecord e d j h u g m t f x q)
    (hl : l=h%60) (em : w=e%4) : cmsEnd l w t m (jsnBottom q m m)=true := by
  have res : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have := H.grade
  have := H.scale
  have := H.offset
  rw [cmsEnd,Bool.and_eq_true,beq_iff_eq]
  exact ⟨yus_end H hl em,by omega⟩

theorem cms_shift (H : EndiveRecord e d j h u g m t f x q) :
    (d-1)/2^u+f=2^(x+1)+(q-1)/2^u := by
  have eq := nerine_shift H.main (show j-x=u+0 by have := H.ux;omega)
  rwa [pow_zero,one_mul,one_mul] at eq

theorem cms_low (H : EndiveRecord e d j h u g m t f x q) (em : w=e%4) :
    endiveDiff (2^t+(q-1)/2^u) (2^w+1)=((d-1)/2^u)%15 := by
  have sc := H.scale
  have off := H.offset
  have ux := H.ux
  have split := H.main.split
  have lt := H.main.lt
  have grade := H.grade
  have oh := H.odd
  have xm : (x+1)%4=t%4 := by omega
  have dp := H.main.big
  have := nerine_fifteen H.band.legal
  have dm : d%15=1 := by omega
  have mod := congrArg (· % 15) H.main.df
  rw [Nat.mul_mod,dm,one_mul,Nat.mod_mod,Nat.add_mod,nerine_cycle e,←em,←Nat.add_mod] at mod
  have fm : f ≡ 2^w+1 [MOD 15] := mod
  have xp : 2^(x+1) ≡ 2^t [MOD 15] := by
    unfold Nat.ModEq
    rw [nerine_cycle (x+1),nerine_cycle t,xm]
  have hit := fm.symm.add_left ((d-1)/2^u)
  rw [cms_shift H] at hit
  exact endive_diff (hit.trans (xp.add_right _))

theorem cms_node (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) (start : 2≤k) (deep : k≤m) :
    cmsNode l w t k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  rw [cmsNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨yus_node bad H hl em start deep,?_⟩
  by_cases ke : k+1=t
  · have off := H.offset
    right
    rw [jsnBottom,show m-k=u by omega,cms_low H em]
    exact (endive_bottom H.main H.band.legal H.eight (by have := H.large;omega)
      H.room rfl (cms_shift H)).1
  exact Or.inl ke

#print axioms cms_end
#print axioms cms_shift
#print axioms cms_low
#print axioms cms_node

end FiveSeedForest
