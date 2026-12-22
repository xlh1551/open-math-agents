import LilacRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lilac_nonsquare (odd : k%2=1) (oq : q%2=1) (id : U=2^k*q) :
    ∀ a : ℕ, a^2≠U := by
  have ord : GalVal k U := by
    rw [id];push_cast
    exact gal_scale_unit (gal_unit q oq) k
  intro a eq
  rw [←eq] at ord
  push_cast at ord
  have nz : (a:ℤ)≠0 := by
    intro zero
    apply gal_ne ord
    rw [zero];norm_num
  obtain ⟨j,hj⟩ := gal_exists nz
  rw [sq] at ord
  have := gal_unique ord (gal_mul hj hj)
  omega

theorem lilac_bracket (ns : ∀ a : ℕ, a^2≠U) (low : R^2<U) (high : U<M^2)
    (dist : M^2=U+c^2*z^2) :
    ∃ a T : ℕ, R≤a ∧ a+1+T=M ∧ a^2<U ∧ U<(a+1)^2 ∧
      T*(M+a+1)<c^2*z^2 ∧ c^2*z^2<(T+1)*(M+a) := by
  let a := Nat.sqrt U
  have lo : a^2<U := lt_of_le_of_ne (by simpa only [sq] using Nat.sqrt_le U) (ns a)
  have hi : U<(a+1)^2 := by simpa only [sq,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt U
  have small : a<M := by
    by_contra! no
    have := Nat.pow_le_pow_left no 2
    omega
  have big : R≤a := by
    by_contra! no
    have := Nat.pow_le_pow_left (show a+1≤R by omega) 2
    omega
  let T := M-(a+1)
  have eq : a+1+T=M := by unfold T;omega
  refine ⟨a,T,big,eq,lo,hi,?_,?_⟩
  · rw [←eq] at dist ⊢
    nlinarith only [hi,dist]
  rw [←eq] at dist ⊢
  nlinarith only [lo,dist]

#print axioms lilac_nonsquare
#print axioms lilac_bracket

end FiveSeedForest
