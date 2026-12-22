import CrocusBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Z X Y H M T W D C Δ : ℤ}
variable {q : ℤ}

structure CrocusBase (j l c L : ℕ) (D q C : ℤ) : Prop where
  low : 2^L≤D
  cap : D≤2^(L+2)
  width : 4*L≤2*j+c
  oq : q%2=1
  qp : 0≤q
  small : |q|≤2^c
  qs : |q^2|≤2^c
  left : l≤c
  right : |C|≤2^c
  prod : |2^l*C|≤2^c
  main : 2^l*D^2+q*D+C=2^j*q

theorem crocus_sum {x y : ℤ} (hx : |x|≤2^a) (hy : |y|≤2^b) :
    |x+y|≤2^(max a b+1) := by
  have h₁ := hx.trans (crocus_pow (le_max_left a b))
  have h₂ := hy.trans (crocus_pow (le_max_right a b))
  have h₃ := abs_add_le x y
  rw [pow_succ]
  omega

theorem crocus_prod {x y : ℤ} (hx : |x|≤2^a) (hy : |y|≤2^b) :
    |x*y|≤2^(a+b) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul hx hy (by positivity) (by positivity)

theorem crocus_small (base : CrocusBase j l c L D q C) (bound : |W|≤2^p) :
    |W^2*q|≤2^(c+2*p) ∧ |W^2*(q^2-4*(2^l*C))|≤2^(c+2*p+3) := by
  have ww := crocus_prod bound bound
  rw [←sq] at ww
  have hn := crocus_prod (show |(4:ℤ)|≤2^2 by decide) base.prod
  rw [←abs_neg (4*(2^l*C))] at hn
  have mid := crocus_sum base.qs hn
  rw [←sub_eq_add_neg] at mid
  exact ⟨(crocus_prod ww base.small).trans (crocus_pow (by omega)),
    (crocus_prod ww mid).trans (crocus_pow (by omega))⟩

#print axioms crocus_sum
#print axioms crocus_prod
#print axioms crocus_small

end FiveSeedForest
