import AniseBasics

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_block (hX : 0<X) :
    (1:ℚ)/2 ≤ ∑ n∈Ioc X (X*2),(1:ℚ)/n := by
  calc
    _ = ∑ _n∈Ioc X (X*2),(1:ℚ)/((X:ℚ)*2) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show X*2-X=X by omega]
      field_simp
    _ ≤ _ := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
      have np : 0<n := by omega
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hi)

theorem anise_dyadic (r : ℕ) : (r:ℚ)/2≤aniseHarmonic (2^r) := by
  have eq (n : ℕ) : Icc 1 n = Ioc 0 n := by ext; simp only [mem_Icc,mem_Ioc];omega
  unfold aniseHarmonic
  rw [eq]
  induction r with
  | zero => simpa only [Nat.cast_zero,zero_div] using
      (show (0:ℚ) ≤ ∑ n∈Ioc 0 ((2:ℕ)^(0:ℕ)),(1:ℚ)/n from sum_nonneg fun _ _ => by positivity)
  | succ r ih =>
    rw [pow_succ,←sum_Ioc_consecutive _ (Nat.zero_le (2^r)) (by omega : 2^r≤2^r*2)]
    push_cast
    rw [add_div]
    exact add_le_add ih (anise_block (by positivity))

#print axioms anise_block
#print axioms anise_dyadic

end FiveSeedForest
