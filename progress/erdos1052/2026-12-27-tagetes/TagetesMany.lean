import TagetesFamily

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def TgtMany (U G e j : ℕ) : Prop :=
  ∃ i : ℕ, i<14 ∧ SldFamily (4+2*i) U G e j

noncomputable def tgtMany (A K U : ℕ) :=
  (range 14).biUnion (fun i => tgtTail (4+2*i) 1 A K U)

theorem tgt_many_sharp (A K U : ℕ) :
    (tgtMany A K U).card≤4760*(U+1)*(A+K+1)*tgtLimit 1 A K := by
  have tot : ∑ i ∈ range 14, (4+2*i)=(238:ℕ) := by decide +kernel
  unfold tgtMany
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range 14) (fun i _ => tgt_tail_sharp (4+2*i) 1 A K U)).trans
  simp only [←sum_mul,←mul_sum,tot]
  exact le_rfl

theorem tgt_many_card (A K U : ℕ) :
    (tgtMany A K U).card≤4760*(U+1)*(A+K+1)*2^K := by
  apply (tgt_many_sharp A K U).trans
  exact Nat.mul_le_mul_left _ ((tgt_limit_le 1 A K).trans (by rw [one_mul]))

theorem tgt_many_short (U : ℕ) (ka : K+4≤A) (kl : 3≤K) :
    (tgtMany A K U).card≤1785*(U+1)*(A+K+1)*2^K := by
  apply (tgt_many_sharp A K U).trans
  rw [tgtLimit,if_pos ⟨rfl,ka,kl⟩]
  have eq : 2^K=8*2^(K-3) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(K-3)=K by omega]
  rw [eq]
  exact le_of_eq (by ring)

theorem tgt_many (bad : PoppyBad e d) (off : TgtMany U G e (bayWidth d))
    (base : 7≤A) (ka : K≤A) (ub : U≤2*K) (span : G≤A+K) :
    Nat.log 2 e≤2*A+4 ∨ e∈tgtMany A K U := by
  obtain ⟨i,hi,h⟩ := off
  rcases tgt_family (Z:=1) (b:=5) bad h (by omega) (Nat.even_iff.mpr (by omega)) (by omega)
    (by omega) (by omega) (by omega) base ka ub span with small|tail
  · exact Or.inl (by omega)
  exact Or.inr (mem_biUnion.mpr ⟨i,mem_range.mpr hi,tail⟩)

#print axioms tgt_many_sharp
#print axioms tgt_many_card
#print axioms tgt_many_short
#print axioms tgt_many

end FiveSeedForest
