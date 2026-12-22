import WisteriaShrink

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

def WisteriaLimit (Q p n K : ℕ) : Prop :=
  ∀ (α β γ : ℤ) (e d w r : ℕ), PoppyBad e d → p<2^bayHeight d-1 →
    α.natAbs≤2^r → (β*Q).natAbs≤(2^r)^2 → γ.natAbs≤(2^r)^2 →
    ¬(p:ℤ)∣ulmusCoeff α (β*Q) γ n →
    ((Q:ℤ)+α*2^w+β*(2^w)^2)*d ≡ 1+γ*(2^w)^2*(d:ℤ)^2 [ZMOD ((2:ℤ)^w)^(n+1)] →
    w≤n*r+K

theorem wisteria_fixed (odd : Odd Q) (pp : p.Prime) (pq : p∣Q)
    (large : padicValNat p (2^Nat.totient Q-1)≤n+1) :
    ∃ K : ℕ, WisteriaLimit Q p n K := by
  let R := Q^(n+1)
  obtain ⟨K,limit⟩ := tarragon_bound odd pp pq (Nat.succ_pos n) large (wisteriaCost Q n+R)
  refine ⟨K,?_⟩
  intro α β γ e d w r bad small ha hb hc unit quad
  by_cases le : r*n≤w
  · obtain ⟨y,py,hy,hit⟩ := ulmus_window odd pp pq (quill_facts bad).1.pos w n unit quad
    have high := hy.trans (wisteria_cost ha hb hc (by positivity) n Q)
    rw [←pow_mul] at high
    have pd : p∣R := pq.trans (dvd_pow_self _ (by omega))
    obtain ⟨z,pz,hz,link⟩ := wisteria_shrink le pd py high hit
    have := limit e d _ _ z bad small pz hz link
    rw [mul_comm n]
    omega
  rw [mul_comm n]
  omega

#print axioms wisteria_fixed

end FiveSeedForest
