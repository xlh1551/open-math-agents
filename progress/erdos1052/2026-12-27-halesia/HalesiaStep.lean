import GleditsiaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def hlsTop (k p : ℕ) : List ℕ :=
  if 2^(k+1)%15=(p+1)%15 then [0,1] else [0]

def hlsLow (w t k n : ℕ) : List ℕ :=
  if (2^(k+1-t)*2^t+n)%15=(2^(k+1-t)*(2^w+1))%15 then [0,1] else [1]

def hlsHigh (l k p : ℕ) : Bool :=
  (p%7 != 2^(l+k)%7) && (p%11 != 2^(l+k)%11) && (p%13 != 2^(l+k)%13) &&
  (p%31 != 2^(l+k)%31) && (p%41 != 2^(l+k)%41)

theorem hls_high (ok : nymHigh l k p=true) : hlsHigh l k p=true := by
  simpa [nymHigh,hlsHigh,and_assoc] using ok

def hlsNode (l _w _t k p n : ℕ) : Bool :=
  decide (p^2<2^(k+2)*(n+1)) && decide (2^(k+2)*n<(p+1)^2) &&
    (p%2 == 0 || hlsHigh l k p)

theorem hls_node (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) (start : 2≤k) (deep : k≤m) :
    hlsNode l w t k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  have node := yus_node bad H hl em start deep
  simp only [xanNode,Bool.and_eq_true] at node
  simp only [hlsNode,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨node.1.1.1,Or.inr (hls_high node.2)⟩

theorem hls_even (old : endiveDigit (endiveDiff A B)=true)
    (nx : endiveDigit (endiveDiff (2*A) (2*B))=true) : A%15=B%15 := by
  simp only [endiveDigit,endiveDiff,Bool.or_eq_true,beq_iff_eq] at old nx
  omega

theorem hls_top (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (start : 2≤k) (deep : k+1≤m) :
    ∃ i ∈ hlsTop k (jsnTop d (bayWidth d) (bayHeight d) k),
      jsnTop d (bayWidth d) (bayHeight d) (k+1)=2*jsnTop d (bayWidth d) (bayHeight d) k+i := by
  obtain ⟨i,hi,eq⟩ := jsn_child (y:=2^bayWidth d-d) (deep.trans (nym_data bad H).2.1)
  change jsnTop d (bayWidth d) (bayHeight d) (k+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) k+i at eq
  refine ⟨i,?_,eq⟩
  unfold hlsTop
  split
  · exact hi
  next nz =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    rcases hi with h|h
    · exact h
    have old := ole_high bad H rfl start (by omega : k≤m)
    have hit := ole_high bad H rfl (by omega : 2≤k+1) deep
    rw [oleHigh,Bool.and_eq_true] at old hit
    have nx := hit.1
    rw [eq,h,pow_succ' 2 (k+1),show 2*jsnTop d (bayWidth d) (bayHeight d) k+1+1=
      2*(jsnTop d (bayWidth d) (bayHeight d) k+1) by omega] at nx
    exact False.elim (nz (hls_even old.1 nx))

theorem hls_children (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) (start : 2≤k) (front : t≤k+1) (deep : k+1≤m) :
    ∃ i ∈ hlsTop k (jsnTop d (bayWidth d) (bayHeight d) k),
    ∃ b ∈ hlsLow w t k (jsnBottom q m k),
      jsnTop d (bayWidth d) (bayHeight d) (k+1)=2*jsnTop d (bayWidth d) (bayHeight d) k+i ∧
      jsnBottom q m (k+1)=2*jsnBottom q m k+b := by
  obtain ⟨i,hi,eq⟩ := hls_top bad H start deep
  obtain ⟨b,hb,be,_⟩ := pav_copy H front deep
  refine ⟨i,hi,b,?_,eq,be⟩
  unfold hlsLow
  split
  · exact hb
  next nz =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢
    rcases hb with h|h
    · have old := yus_node bad H hl em start (by omega : k≤m)
      have hit := yus_node bad H hl em (by omega : 2≤k+1) deep
      simp only [xanNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at old hit
      have pre := old.1.2.resolve_left (by omega)
      have nex := hit.1.2.resolve_left (by omega)
      rw [be,h,add_zero,show k+1+1-t=k+1-t+1 by omega,pow_succ' 2 (k+1-t),
        mul_assoc 2,mul_assoc 2,←mul_add] at nex
      exact False.elim (nz (hls_even pre nex))
    exact h

#print axioms hls_high
#print axioms hls_node
#print axioms hls_even
#print axioms hls_top
#print axioms hls_children

end FiveSeedForest
