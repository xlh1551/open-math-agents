import HalesiaTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hls_can_one (mem : 1 ∈ hlsTop k p) : hlsWait (hlsC k p)=0 := by
  have eq : 2^(k+1)%15=(p+1)%15 := by
    unfold hlsTop at mem
    split at mem
    · assumption
    simp at mem
  have zero : hlsC k p=0 := by unfold hlsC endiveDiff;rw [eq];omega
  rw [zero]
  rfl

theorem hls_tree (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, i≤m → znbHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (tp : 34≤t) (start : 2≤k) (lt : k<t) (s : ℕ) (le : t≤k+s+1) :
    hlsTree l s k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have off := H.offset
  induction s generalizing k with
  | zero =>
    have old := ole_high bad H hl start (by omega : k≤m)
    rw [oleHigh,Bool.and_eq_true] at old
    rw [hlsTree,Bool.and_eq_true,Bool.and_eq_true,hlsRun]
    refine ⟨⟨old.1,?_⟩,hls_start bad H hl avoid tp (by omega)⟩
    split
    · rfl
    exact hls_high old.2
  | succ s ih =>
    have old := ole_high bad H hl start (by omega : k≤m)
    rw [oleHigh,Bool.and_eq_true] at old
    rw [hlsTree,Bool.and_eq_true,Bool.and_eq_true,hlsRun,Bool.or_eq_true,Bool.or_eq_true]
    refine ⟨⟨old.1,?_⟩,?_⟩
    · split
      · rfl
      exact hls_high old.2
    by_cases eq : k+1=t
    · exact Or.inl (Or.inl (hls_start bad H hl avoid tp eq))
    obtain ⟨i,hi,child⟩ := hls_top bad H start (by omega : k+1≤m)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega)
    rw [hlsTree,Bool.and_eq_true,child] at step
    have hit := step.2
    have bit : i=0 ∨ i=1 := by
      unfold hlsTop at hi
      split at hi <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hi <;> omega
    rcases bit with rfl|rfl
    · have dg : endiveDigit (hlsC k (jsnTop d (bayWidth d) (bayHeight d) k))=true := old.1
      rw [add_zero,(hls_zero dg).2] at hit
      exact Or.inl (Or.inr hit)
    have zero := hls_can_one hi
    rw [hls_one zero,show hlsWait 0=0 by rfl] at hit
    have prime := hls_high (nym_high bad H hl (by omega : k+1≤m))
    rw [child] at prime
    right
    rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨zero,prime⟩,hit⟩

#print axioms hls_can_one
#print axioms hls_tree

end FiveSeedForest
