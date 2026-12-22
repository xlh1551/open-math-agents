import VervainGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def vervainSet (N k : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun e => 1<e ∧ e<(256*(max 256 e.minFac)^4)^k

theorem vervain_cut (big : 8≤b) (N k : ℕ) :
    vervainSet N k ⊆ Icc 1 ((256*(2^b)^4)^k) ∪ umberCover N b := by
  intro e m
  obtain ⟨mem,gt,small⟩ := mem_filter.mp m
  have le := (mem_Icc.mp mem).2
  apply mem_union.mpr
  rcases le_or_gt e.minFac (2^b) with lo|hi
  · have a : 256≤2^b := Nat.pow_le_pow_right (by decide : 0<2) big
    exact Or.inl (mem_Icc.mpr ⟨gt.le,small.le.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le a lo) 4)) k)⟩)
  exact Or.inr (umber_cover ⟨by omega,fun _ hp dv =>
    hi.trans_le (Nat.minFac_le_of_dvd hp.two_le dv)⟩ gt le)

theorem vervain_count (N : ℕ) (kp : 2≤k) :
    Nat.log 2 N*(vervainSet N k).card≤(1+8*k*2^(8*k))*N := by
  let t := Nat.log 2 N
  rcases lt_or_ge t (56*k) with small|high
  · have card := card_le_card (show vervainSet N k ⊆ Icc 1 N from filter_subset _ _)
    rw [Nat.card_Icc,show N+1-1=N by omega] at card
    have pow : 8≤2^(8*k) := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤8*k by omega)
    have := Nat.mul_le_mul_left (8*k) pow
    exact Nat.mul_le_mul (show t≤1+8*k*2^(8*k) by omega) card
  have pos : 0<N := by
    by_contra! no
    have zero : N=0 := by omega
    simp only [t,zero,Nat.log_zero_right] at high
    omega
  let b := t/(8*k)+1
  obtain ⟨big,tb,_⟩ := vervain_scale kp high (show b=t/(8*k)+1 by rfl)
  have cap : N≤(2^b)^(8*k) := by
    rw [←pow_mul,mul_comm b]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le.trans
      (Nat.pow_le_pow_right (by decide) tb)
  have cut := vervain_cutoff kp high (show b=t/(8*k)+1 by rfl) (Nat.pow_log_le_self 2 pos.ne')
  exact vervain_union (by omega) cap cut tb (vervain_cut big N k)

#print axioms vervain_cut
#print axioms vervain_count

end FiveSeedForest
