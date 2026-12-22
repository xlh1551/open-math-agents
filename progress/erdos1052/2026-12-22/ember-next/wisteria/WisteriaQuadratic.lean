import WisteriaMaximum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

def WisteriaQuadratic (Q D K : ℕ) : Prop :=
  ∀ (α β : ℤ) (t e d w r : ℕ), PoppyBad e d → 8*Q≤e →
    α.natAbs≤2^r → (β*Q).natAbs≤(2^r)^2 → t≤2*r →
    ((Q:ℤ)+α*2^w+β*(2^w)^2)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^bayWidth d] →
    w≤D*r+K ∨ bayWidth d<(D+1)*w

theorem wisteria_quadratic (odd : Odd Q) (pp : p.Prime) (pq : p∣Q) :
    ∃ K : ℕ, WisteriaQuadratic Q (2*(padicValNat p (2^Nat.totient Q-1)-1)) K := by
  let M := padicValNat p (2^Nat.totient Q-1)-1
  obtain ⟨K,limit⟩ := wisteria_max odd pp pq M
  refine ⟨K,?_⟩
  intro α β t e d w r bad large ha hb hc quad
  have pc : ¬(p:ℤ)∣(2:ℤ)^t := by
    intro h
    have ht : p∣(2:ℕ)^t := by exact_mod_cast h
    exact tarragon_odd odd pp pq ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      (pp.dvd_of_dvd_pow ht))
  have pr : (p:ℤ)∣Q := by exact_mod_cast pq
  obtain ⟨n,lo,hi,unit⟩ := ulmus_interval pp pr pc α β M
  by_cases fit : (n+1)*w≤bayWidth d
  · have := Nat.le_of_dvd odd.pos pq
    have small := ulmus_small (p:=p) bad (by omega)
    have hpow : ((2:ℤ)^t).natAbs≤((2:ℕ)^r)^2 := by
      rw [Int.natAbs_pow,←pow_mul,mul_comm r]
      exact Nat.pow_le_pow_right (by decide : 0<2) hc
    have link := quad.of_dvd (pow_dvd_pow (2:ℤ) fit)
    rw [mul_comm (n+1),pow_mul] at link
    have hit := limit n hi (by unfold M at lo;omega) α β _ e d w r bad small ha hb hpow unit link
    exact Or.inl (hit.trans (Nat.add_le_add_right (Nat.mul_le_mul_right r hi) _))
  exact Or.inr (lt_of_lt_of_le (by omega : bayWidth d<(n+1)*w)
    (Nat.mul_le_mul_right w (Nat.succ_le_succ hi)))

#print axioms wisteria_quadratic

end FiveSeedForest
