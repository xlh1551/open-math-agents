import AniseOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_exchange (Y : ℕ) (f : ℕ → ℚ) :
    (∑ m∈Icc 1 Y, ∑ b∈m.divisors,f b) =
      ∑ b∈Icc 1 Y,((Y/b:ℕ):ℚ)*f b := by
  let C (b : ℕ) := (range Y.succ).filter fun m => m≠0 ∧ b∣m
  have eq (m b : ℕ) : m∈Icc 1 Y ∧ b∈m.divisors ↔ m∈C b ∧ b∈Icc 1 Y := by
    simp only [C,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨⟨lo,le⟩,hb⟩
      exact ⟨⟨by omega,by omega,(Nat.mem_divisors.mp hb).1⟩,Nat.pos_of_mem_divisors hb,
        (Nat.divisor_le hb).trans le⟩
    rintro ⟨⟨le,nz,dvd⟩,_⟩
    exact ⟨⟨by omega,by omega⟩,Nat.mem_divisors.mpr ⟨dvd,nz⟩⟩
  rw [sum_comm' eq]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_const,nsmul_eq_mul,show (C b).card=Y/b from Nat.card_multiples' Y b]

theorem anise_multiples (Y : ℕ) :
    (∑ m∈Icc 1 Y,aniseSigma m^2) ≤
      2*Y*∑ b∈Icc 1 Y,aniseHarmonic b*(1/(b:ℚ)^2) := by
  refine (sum_le_sum fun m (_ : m∈Icc 1 Y) => anise_sorted m).trans ?_
  rw [←mul_sum,anise_exchange Y (fun b => aniseHarmonic b*(1/b)),mul_assoc _ (Y:ℚ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hn : 0≤aniseHarmonic b := sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le
    (by positivity : 0≤aniseHarmonic b*(1/b))).trans ?_
  exact le_of_eq (by simp only [div_eq_mul_inv];ring)

#print axioms anise_exchange
#print axioms anise_multiples

end FiveSeedForest
