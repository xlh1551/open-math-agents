import UlmusBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_small (bad : PoppyBad e d) (large : 8*p≤e) : p<2^bayHeight d-1 := by
  obtain ⟨_,_,big,_,fail,_⟩ := quill_facts bad
  have := (nerine_growth (by omega : 361≤e)).2
  have := Nat.lt_two_pow_self (n:=bayHeight d)
  omega

theorem ulmus_quadratic (odd : Odd Q) (gt : 1<Q) (t : ℕ) (α β : ℤ) :
    ∃ K : ℕ, ∀ (e d w : ℕ), PoppyBad e d → 8*Q≤e →
      ((Q:ℤ)+α*2^w+β*(2^w)^2)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^bayWidth d] →
      w<K ∨ bayWidth d<K*w := by
  obtain ⟨p,pp,pq⟩ := Nat.exists_prime_and_dvd gt.ne'
  have pc : ¬(p:ℤ)∣(2:ℤ)^t := by
    intro bad
    have h : p∣(2:ℕ)^t := by exact_mod_cast bad
    exact tarragon_odd odd pp pq ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      (pp.dvd_of_dvd_pow h))
  obtain ⟨N,K,ob⟩ := ulmus_bound odd pp pq pc α β
  refine ⟨max K (N+1),?_⟩
  intro e d w bad large quad
  by_cases fit : (N+1)*w≤bayWidth d
  · have := Nat.le_of_dvd odd.pos pq
    have small := ulmus_small (p:=p) bad (by omega)
    left
    apply lt_of_lt_of_le _ (le_max_left _ _)
    apply ob e d w bad small
    rw [←pow_mul,mul_comm w]
    exact quad.of_dvd (pow_dvd_pow _ fit)
  right
  exact lt_of_lt_of_le (by omega : bayWidth d<(N+1)*w) (Nat.mul_le_mul_right w (le_max_right _ _))

#print axioms ulmus_small
#print axioms ulmus_quadratic

end FiveSeedForest
