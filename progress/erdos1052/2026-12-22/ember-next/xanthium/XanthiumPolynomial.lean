import XanthiumMultiplier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem xanthium_log (ap : 0<A) (scale : A≤a^t) (high : 2^(2*(D*t)+C+4)≤a) :
    D*Nat.log 2 A+C<a := by
  let n := Nat.log 2 a
  have large : 2*(D*t)+C+4≤n := Nat.le_log_of_pow_le (by decide : 1<2) high
  have pos : 0<a := lt_of_lt_of_le (by positivity) high
  have sqr := (valerian_growth (show 4≤n by omega)).trans (Nat.pow_log_le_self 2 pos.ne')
  have top : A≤2^((n+1)*t) := by
    rw [pow_mul]
    exact scale.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) a).le t)
  have le : Nat.log 2 A≤(n+1)*t := by
    have aux := (Nat.pow_log_le_self 2 ap.ne').trans top
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp aux
  have cmp := Nat.mul_le_mul_left D le
  rw [mul_comm (n+1),←mul_assoc,mul_add,mul_one] at cmp
  have sub := Nat.mul_le_mul_right n (show D*t+1≤n by omega)
  rw [Nat.succ_mul] at sub
  rw [sq] at sqr
  omega

theorem xanthium_polynomial (B b t : ℕ) :
    ∃ a₀ : ℕ, ∀ (e d a A : ℕ), a₀≤a → PoppyBad e d → e.Prime → 1≤A → A≤a^t →
      A*2^a≤e+B → e≤A*2^a+B → 2*bayWidth d+Nat.log 2 e+b<e := by
  obtain ⟨D,C,lim⟩ := xanthium_multiple B b
  refine ⟨2^(2*(D*t)+C+4),?_⟩
  intro e d a A high bad ep ap scale left right
  by_contra! narrow
  exact (xanthium_log ap scale high).not_ge (lim e d a A bad ep narrow ap left right)

theorem xanthium_exponential (B b : ℕ) :
    ∃ H a₀ : ℕ, 1≤H ∧ ∀ (e d a A : ℕ), a₀≤a → PoppyBad e d → e.Prime → 1≤A → A≤2^(a/H) →
      A*2^a≤e+B → e≤A*2^a+B → 2*bayWidth d+Nat.log 2 e+b<e := by
  obtain ⟨D,C,lim⟩ := xanthium_multiple B b
  refine ⟨D+1,(D+1)*(C+1),by omega,?_⟩
  intro e d a A high bad ep ap scale left right
  by_contra! narrow
  have log := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_log_le_self 2 (by omega : A≠0)).trans scale)
  have cap := (Nat.le_div_iff_mul_le (by omega)).mp log
  have lo := lim e d a A bad ep narrow ap left right
  rw [mul_comm,Nat.succ_mul] at cap
  have aux := Nat.mul_le_mul_left D (show Nat.log 2 A≤C by omega)
  rw [Nat.succ_mul,mul_add,mul_one] at high
  omega

#print axioms xanthium_log
#print axioms xanthium_polynomial
#print axioms xanthium_exponential

end FiveSeedForest
