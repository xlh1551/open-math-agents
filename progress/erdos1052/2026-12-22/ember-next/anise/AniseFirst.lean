import AniseDecompose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_first (hr : zephyrOmit g≠0) (X : ℕ) :
    aniseHarmonic X ≤ aniseSquare X * (aniseSigma (zephyrOmit g) * aniseFree X g) := by
  let V := Icc 1 X ×ˢ ((zephyrOmit g).divisors ×ˢ zephyrDivisors X g)
  let f : ℕ × ℕ × ℕ → ℕ := fun p => p.1^2*(p.2.1*p.2.2)
  have sub : Icc 1 X⊆V.image f := by
    intro n hn
    obtain ⟨s,hs,m,hm,a,ha,eq⟩ := anise_decompose hr hn
    exact mem_image.mpr ⟨(s,m,a),mem_product.mpr ⟨hs,mem_product.mpr ⟨hm,ha⟩⟩,eq⟩
  refine (anise_cover _ _ f (fun n => (1:ℚ)/n) (fun _ => by positivity) sub).trans ?_
  unfold V f aniseSquare aniseSigma aniseFree
  rw [sum_product,sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun s _ => ?_
  rw [sum_product,sum_mul,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Nat.cast_mul,Nat.cast_pow,one_div,mul_inv]

#print axioms anise_first

end FiveSeedForest
