import WisteriaFixed

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem wisteria_max (odd : Odd Q) (pp : p.Prime) (pq : p∣Q) (M : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, n≤2*M → padicValNat p (2^Nat.totient Q-1)≤n+1 →
      WisteriaLimit Q p n K := by
  have all : ∀ n : ℕ, ∃ k : ℕ, padicValNat p (2^Nat.totient Q-1)≤n+1 →
      WisteriaLimit Q p n k := by
    intro n
    by_cases big : padicValNat p (2^Nat.totient Q-1)≤n+1
    · obtain ⟨k,lim⟩ := wisteria_fixed odd pp pq big
      exact ⟨k,fun _ => lim⟩
    exact ⟨0,fun h => (big h).elim⟩
  choose F hF using all
  refine ⟨(Finset.range (2*M+1)).sup F,?_⟩
  intro n le large α β γ e d w r bad small ha hb hc unit quad
  have step := hF n large α β γ e d w r bad small ha hb hc unit quad
  exact step.trans (Nat.add_le_add_left (le_sup (f:=F) (mem_range.mpr (by omega))) _)

#print axioms wisteria_max

end FiveSeedForest
