import VeronicaRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c : ℤ}

theorem veronica_multiple (H : GingerRecord e d j h u g m q k) (C : ℕ) :
    2^(a+1)∣C*k*2^a := by
  have even : 2∣k := by have := hyssop_even H;omega
  rw [pow_succ']
  exact mul_dvd_mul (dvd_mul_of_dvd_right even _) (dvd_refl _)

theorem veronica_resonance (H : GingerRecord e d j h u g m q k)
    (oa : Odd A) (near : u≤a+1) (eq : A*2^u=C*k*2^a)
    (rep : (A:ℤ)*e=C*2^a+c) :
    u=a+1 ∧ C*k=2*A ∧ (C:ℤ)*(2^u-e*k)= -2*c := by
  have ua : u=a+1 := by
    by_contra ne
    have dv : 2^(u+1)∣A*2^u := by
      rw [eq]
      exact (pow_dvd_pow 2 (by omega : u+1≤a+1)).trans (veronica_multiple H C)
    rw [pow_succ,mul_comm A] at dv
    exact Nat.not_even_iff_odd.mpr oa (even_iff_two_dvd.mpr
      (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^u) dv))
  have ck : C*k=2*A := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a)
    rw [mul_comm _ (C*k),←eq,ua,pow_succ]
    ring
  refine ⟨ua,ck,?_⟩
  have ck' : (C:ℤ)*k=2*A := by exact_mod_cast ck
  rw [ua,pow_succ]
  linear_combination -2 * rep - (e:ℤ) * ck'

#print axioms veronica_multiple
#print axioms veronica_resonance

end FiveSeedForest
