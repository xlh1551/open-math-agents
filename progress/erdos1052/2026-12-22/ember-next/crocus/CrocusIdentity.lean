import BerberisOvershoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}

structure CrocusDet (i w : ℕ) (Q X Y H Z Δ : ℤ) : Prop where
  big : 2 ≤ i
  wide : 0 < w
  oq : Q%2=1
  oz : Z%2=1
  oy : Y%2=1
  od : Δ%2=1
  tail : Q*2^w=Z+H^2
  lin : X*H+Y=2^i*Z
  disc : X^2=Δ+4*2^i*Y

theorem crocus_identity (det : CrocusDet i w Q X Y H Z Δ) :
    Y^2+Δ*Z-Q*2^w*Δ = 2^i*(4*Q*2^w*Y-2^i*Z^2-2*Y*Z) := by
  have m1 := congrArg (fun t : ℤ => t^2) det.lin
  have m2 := congrArg (fun t : ℤ => t*H^2) det.disc
  have m3 := congrArg (fun t : ℤ => t*Δ) det.tail
  have m4 := congrArg (fun t : ℤ => t*(2*Y)) det.lin
  have m5 := congrArg (fun t : ℤ => t*(4*2^i*Y)) det.tail
  linear_combination -m1 + m2 - m3 + m4 - m5

theorem crocus_parity (det : CrocusDet i w Q X Y H Z Δ) :
    ∃ r : ℤ, r%2=1 ∧ Y^2+Δ*Z-Q*2^w*Δ = 2^(i+1)*r := by
  obtain ⟨c,hc⟩ := pow_dvd_pow (2:ℤ) det.big
  refine ⟨2*(Q*2^w*Y-c*Z^2)-Y*Z,?_,?_⟩
  · have : Y*Z%2=1 := by rw [Int.mul_emod,det.oy,det.oz];decide
    omega
  · rw [crocus_identity det,pow_succ _ i,hc];ring

theorem crocus_order {x y : ℤ} (odd : x%2=1) (eq : 2^i*x=2^w*y) : w ≤ i := by
  by_contra! high
  obtain ⟨c,hc⟩ := pow_dvd_pow (2:ℤ) (show i+1≤w by omega)
  rw [hc,pow_succ,mul_assoc,mul_assoc] at eq
  have := mul_left_cancel₀ (by positivity : (2:ℤ)^i≠0) eq
  omega

#print axioms crocus_identity
#print axioms crocus_parity
#print axioms crocus_order

end FiveSeedForest
