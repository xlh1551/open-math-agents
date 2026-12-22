import VervainLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_exponents (N : ℕ) :
    Nat.log 2 N*(vervainExponents N).card≤160*N := by
  let t := Nat.log 2 N
  rcases lt_or_ge t 160 with small|big
  · have card := card_le_card (vervain_support N)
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
    (vervain_log_cut (by unfold b;omega) rfl)

theorem vervain_pairs (N : ℕ) :
    Nat.log 2 N*(vervainPairs N).card≤160*N := by
  rw [←vervain_projection N]
  exact vervain_exponents N


theorem vervain_log_global (N : ℕ) :
    ∃ E : Finset ℕ, E⊆Icc 1 N ∧ Nat.log 2 N*E.card≤160*N ∧
      ∀ {e m : ℕ} (F : NettleForest), m∈F.nodes → (∀p∈F.nodes,m≤p) →
        (∀p∈F.nodes,Nat.Prime p) → Odd e → F.value∣2^e+1 →
        e≤N → e∉E → 4*F.cost m+Nat.log 2 e≤e+15 := by
  refine ⟨vervainExponents N,vervain_support N,vervain_exponents N,?_⟩
  intro e m F mm least prime odd dvd le out
  by_contra! fail
  have bad : VervainBad e F.value := ⟨odd,dvd,F,m,rfl,mm,least,prime,fail⟩
  exact out (mem_image.mpr ⟨(e,F.value),vervain_mem.mpr ⟨le,bad⟩,rfl⟩)

#print axioms vervain_exponents
#print axioms vervain_pairs
#print axioms vervain_log_global

end FiveSeedForest
