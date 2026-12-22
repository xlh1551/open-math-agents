import UlmusWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_bound (odd : Odd Q) (pp : p.Prime) (pq : p∣Q) (pc : ¬(p:ℤ)∣γ)
    (α β : ℤ) :
    ∃ N K : ℕ, ∀ (e d w : ℕ), PoppyBad e d → p<2^bayHeight d-1 →
      ((Q:ℤ)+α*2^w+β*(2^w)^2)*d ≡ 1+γ*(2^w)^2*(d:ℤ)^2 [ZMOD ((2:ℤ)^w)^(N+1)] →
      w<K := by
  have pr : (p:ℤ)∣Q := by exact_mod_cast pq
  obtain ⟨N,le,_,unit⟩ := ulmus_interval pp pr pc α β (padicValNat p (2^Nat.totient Q-1))
  let B := ulmusSize Q N (ulmusCoeff α (β*Q) γ)+Q^(N+1)
  obtain ⟨K,bound⟩ := tarragon_bound odd pp pq (Nat.succ_pos N) (by omega) B
  refine ⟨N,K,?_⟩
  intro e d w bad small quad
  obtain ⟨y,py,hy,hit⟩ := ulmus_window odd pp pq (quill_facts bad).1.pos w N unit quad
  exact bound e d (w*N) w y bad small py hy hit

#print axioms ulmus_bound

end FiveSeedForest
