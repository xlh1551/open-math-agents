import FernTerminal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_small (big : 1<q) (up : 0<u)
    (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (disc : q^2≤4*2^u) :
    2^u≤q^2 ∧ q≤16*(a/u+3)^4 ∧ Nat.sqrt (4*2^u)≤q+16*(a/u+3)^2 := by
  obtain ⟨H,lo,hi,bh,am⟩ := fern_terminal up big eq disc
  have bound : q≤4*H^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<q)
    nlinarith only [disc,bh]
  have rhs : q≤16*(a/u+3)^4 := by
    nlinarith only [bound,Nat.pow_le_pow_left hi 2]
  refine ⟨acacia_bound big up eq,rhs,?_⟩
  let Q := Nat.sqrt (4*2^u)
  have le : Q*(H-1)≤q*H := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow,mul_pow,sq Q]
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_le _)).trans am
  have step : q*H≤(q+8*H)*(H-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    have hn := Nat.mul_le_mul_left H lo
    have := (show q*H+(q+8*H)≤(q+8*H)*H by nlinarith only [bound,hn])
    omega
  have := Nat.le_of_mul_le_mul_right (le.trans step) (by omega)
  change Q≤_
  omega

#print axioms fern_small

end FiveSeedForest
