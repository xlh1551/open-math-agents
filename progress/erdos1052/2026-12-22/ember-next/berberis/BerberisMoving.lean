import BerberisScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def berberisMoving (N : ℕ) (G : ℕ → Finset ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun e => ∃g∈G (Nat.log 2 e),AsterAt e g

theorem berberis_cover (N : ℕ) (G : ℕ → Finset ℕ) (eq : t=Nat.log 2 N) :
    (berberisMoving N G).card ≤ 2^(t/2)+∑s∈Icc (t/2) t,(asterSet 1 (2^(s+1)) (G s)).card := by
  have sub : berberisMoving N G ⊆ range (2^(t/2)) ∪
      (Icc (t/2) t).biUnion (fun s => asterSet 1 (2^(s+1)) (G s)) := by
    intro e he
    obtain ⟨mem,hg⟩ := mem_filter.mp he
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    by_cases low : e < 2^(t/2)
    · exact mem_union_left _ (mem_range.mpr low)
    have bound := Nat.lt_pow_succ_log_self (by decide : 1<2) e
    exact mem_union_right _ (mem_biUnion.mpr ⟨Nat.log 2 e,mem_Icc.mpr
      ⟨Nat.le_log_of_pow_le (by decide) (le_of_not_gt low),eq.symm ▸ Nat.log_mono_right hi⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,hg⟩⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  exact Nat.add_le_add_left card_biUnion_le _

theorem berberis_tail (G : ℕ → Finset ℕ) (high : 252≤t/2)
    (small : ∀s≥t/2,(48*k)^2*2^26*(G s).card ≤ s) :
    6*k*t*(∑s∈Icc (t/2) t,(asterSet 1 (2^(s+1)) (G s)).card) ≤ 2^t := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
  rw [←mul_assoc,Finset.mul_sum]
  apply le_trans _ (berberis_geometric t)
  refine sum_le_sum fun s hs => ?_
  have le := (mem_Icc.mp hs).1
  apply le_trans _ (berberis_block (G s) (high.trans le) (small s le))
  exact Nat.mul_le_mul_right _ (by
    rw [show 4*(6*k*t)=24*t*k by ring,show 48*k*(s+1)=48*(s+1)*k by ring]
    exact Nat.mul_le_mul_right _ (by omega))

#print axioms berberis_cover
#print axioms berberis_tail

end FiveSeedForest
