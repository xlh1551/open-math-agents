import KnautiaLarge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem kna_scale (hit : (2:ℤ)^(e/2+k) ≡ R [ZMOD L])
    (md : (q:ℤ) ≡ 2^u+(1-2^t*(2^(e/2)))^2 [ZMOD L]) (shift : k=t+a) :
    (2:ℤ)^(2*a)*q ≡ 2^(2*a)*2^u+(2^a-R)^2 [ZMOD L] := by
  have eq : (2:ℤ)^a*(2^t*2^(e/2))=2^(e/2+k) := by
    rw [←pow_add,←pow_add,show a+(t+e/2)=e/2+k by omega]
  have cmp := md.mul_left (2^(2*a))
  rw [mul_add,show (2:ℤ)^(2*a)*(1-2^t*2^(e/2))^2=(2^a-2^(e/2+k))^2 by
    rw [mul_comm 2 a,pow_mul,←mul_pow,mul_sub,mul_one,eq]] at cmp
  apply cmp.trans
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact ((hit.neg.add_left (2^a)).pow 2).add_left _

theorem kna_smaller (lo : 2^u+9≤q) (sign : R=1 ∨ R= -1) (a : ℕ) :
    (0:ℤ)<2^(2*a)*2^u+(2^a-R)^2 ∧
    (2:ℤ)^(2*a)*2^u+(2^a-R)^2<2^(2*a)*q := by
  have big : (1:ℤ)≤2^a := one_le_pow₀ (by decide)
  have cmp : (2:ℤ)^u+9≤q := by exact_mod_cast lo
  have le := mul_le_mul_of_nonneg_left cmp (show (0:ℤ)≤2^(2*a) by positivity)
  refine ⟨by positivity,?_⟩
  rw [mul_comm 2 a,pow_mul] at le ⊢
  rcases sign with rfl|rfl <;> nlinarith only [big,le,sq_nonneg ((2:ℤ)^a-1)]

#print axioms kna_scale
#print axioms kna_smaller

end FiveSeedForest
