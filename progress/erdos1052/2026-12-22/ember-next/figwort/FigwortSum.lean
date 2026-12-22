import FigwortAppend

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℤ}

theorem fg_sum (wp : 1≤W) (chain : FgChain x W L m) :
    ∃ A F : ℤ, ∃ f : ℕ → ℤ, 0≤A ∧ A≤W ∧ 0≤F ∧ F≤W ∧
      (∀ i<L, |f i|≤W) ∧ (xerSupport L f).card≤m ∧
      W*acInitial x L=xerPartial (-A) f L+2^L*F := by
  induction chain with
  | @first L q pos per factor =>
    obtain ⟨A,F,ap,aq,fp,fq,eq⟩ := fg_block per pos wp factor
    refine ⟨A,F,fun _ => 0,ap,aq,fp,fq,?_,?_,?_⟩
    · intro i _
      rw [abs_zero]
      omega
    · simp [xerSupport]
    have z : acInitial x 0=0 := by simp [acInitial]
    rw [z,zero_add,pow_zero] at eq
    simp only [xerPartial,mul_zero,sum_const_zero,add_zero]
    linear_combination eq
  | @snoc a v m q _ step pos per factor ih =>
    obtain ⟨A,F,f,ap,aw,fp,fw,bound,card,eq⟩ := ih
    obtain ⟨B,G,bp,bw,gp,gw,more⟩ := fg_block per pos wp factor
    have val : |F-B|≤W := by rw [abs_le];omega
    obtain ⟨small,cnt,sum⟩ := fg_append (C := -A) bound wp val step
    refine ⟨A,G,fgAppend f a (F-B),ap,aw,gp,gw,small,cnt.trans (Nat.succ_le_succ card),?_⟩
    rw [sum]
    linear_combination more+eq

theorem fg_mod (wp : 1≤W) (chain : FgChain x W L m) :
    ∃ A : ℤ, ∃ f : ℕ → ℤ, 0≤A ∧ A≤W ∧ (∀ i<L, |f i|≤W) ∧ (xerSupport L f).card≤m ∧
      (2:ℤ)^L∣W*x-xerPartial (-A) f L := by
  obtain ⟨A,F,f,ap,aw,_,_,bound,card,eq⟩ := fg_sum wp chain
  refine ⟨A,f,ap,aw,bound,card,F+W*((x/2^L:ℕ):ℤ),?_⟩
  have z : acInitial x L+2^L*((x/2^L:ℕ):ℤ)=x := by
    unfold acInitial
    exact_mod_cast Nat.mod_add_div x (2^L)
  linear_combination eq-W*z

#print axioms fg_sum
#print axioms fg_mod

end FiveSeedForest
