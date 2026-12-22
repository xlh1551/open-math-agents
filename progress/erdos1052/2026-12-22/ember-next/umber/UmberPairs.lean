import UmberCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umber_exponents (N : ℕ) :
    Nat.log 2 N*(poppyExponents N 0 0).card≤160*N := by
  let t := Nat.log 2 N
  rcases lt_or_ge t 160 with small|big
  · have card := card_le_card (umber_support N)
    rw [Nat.card_Icc,show N+1-1=N by omega] at card
    exact Nat.mul_le_mul small.le card
  have pos : 0<N := by
    by_contra! no
    have zero : N=0 := by omega
    simp only [t,zero,Nat.log_zero_right] at big
    omega
  let b := t/5+1
  have cap : N≤(2^b)^5 := by
    rw [←pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold b t;omega))
  have cut := umber_cutoff big (show b=t/5+1 by rfl) (Nat.pow_log_le_self 2 pos.ne')
  exact umber_union N b t cap cut (by unfold b;omega) (by unfold b;omega)
    (umber_cut (by unfold b;omega) rfl)

theorem umber_pairs (N : ℕ) :
    Nat.log 2 N*(poppyPairs N 0 0).card≤160*N := by
  rw [←quill_projection N 0 0]
  exact umber_exponents N

theorem umber_mem_all : (e,d)∈poppyPairs N 0 0 ↔ e≤N ∧ PoppyBad e d := by
  simp [poppy_mem]

#print axioms umber_exponents
#print axioms umber_pairs
#print axioms umber_mem_all

end FiveSeedForest
