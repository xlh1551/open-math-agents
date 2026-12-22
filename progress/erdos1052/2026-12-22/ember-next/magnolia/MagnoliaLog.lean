import MagnoliaGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem magnolia_choice (size : 7≤M) (pick : t=Nat.log 15 (Nat.log 2 M)/4)
    (large : 9≤t) (scale : 16*A≤t) :
    2^(15^(4*t))≤M ∧ (Nat.log 2 M)^A≤2^(2*t^2) := by
  have wide : 1≤Nat.log 2 M := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤M)
  have fit : 4*t≤Nat.log 15 (Nat.log 2 M) := by omega
  have step := (Nat.pow_le_pow_right (by decide : 0<15) fit).trans
    (Nat.pow_log_le_self 15 (by omega))
  refine ⟨(Nat.pow_le_pow_right (by decide : 0<2) step).trans
    (Nat.pow_log_le_self 2 (by omega)),?_⟩
  have upper : Nat.log 2 M≤15^(4*(t+1)) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1<15) (Nat.log 2 M)).le.trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap := upper.trans (Nat.pow_le_pow_left (by decide : 15≤(2:ℕ)^4) _)
  apply (Nat.pow_le_pow_left cap A).trans
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul scale (show t+1≤2*t by omega)]

theorem magnolia_log_growth (A M : ℕ) (size : 7≤M)
    (high : max 9 (16*A)≤Nat.log 15 (Nat.log 2 M)/4) :
    ∃E : Finset ℕ,(Nat.log 2 M)^A*E.card<M ∧ (∀e∈E,100*M<e ∧ e≤200*M) ∧
      ∀e : ℕ,100*M<e → e≤200*M → e∉E →
        ∀L d c : ℕ,2*L+2≤M*(Nat.log 2 M)^A → 1<d → d∣2^e+1 → d<2^e+1 → e<2*c →
          L*2^c<elmDistance d (2^c)^2 ∨
            ∃u : ℕ,2≤u ∧ e=3*u ∧ c=2*u ∧ d+2^u=2^(2*u)+1 := by
  obtain ⟨large,scale⟩ := max_le_iff.mp high
  obtain ⟨big,cap⟩ := magnolia_choice size rfl large scale
  obtain ⟨E,count,sub,gap⟩ := magnolia_superlinear _ M large big
  refine ⟨E,(Nat.mul_le_mul_right _ cap).trans_lt count,sub,?_⟩
  intro e lo hi good L d c fit one dv proper upper
  rcases gap e lo hi good L d c (fit.trans (Nat.mul_le_mul_left M cap)) one dv proper upper with
    yes | ⟨u,hu,eq,pair⟩
  · exact Or.inl yes
  rcases pair with ⟨ca,_⟩|hit
  · omega
  exact Or.inr ⟨u,hu,eq,hit⟩

#print axioms magnolia_choice
#print axioms magnolia_log_growth

end FiveSeedForest
