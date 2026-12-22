import AbeliaLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def acDigit (x i : ℕ) : ℤ := ((x / 2^i % 2 : ℕ) : ℤ)

def acCoeff (x p i : ℕ) : ℤ :=
  if p≤ i then acDigit x (i-p)-acDigit (x/2^p) (i-p) else 0

theorem ac_bit (x i : ℕ) : acDigit x i=if x.testBit i then 1 else 0 := by
  have eq : x.testBit i=(x/2^i).testBit 0 := by rw [Nat.testBit_div_two_pow,zero_add]
  rw [eq,Nat.testBit_zero]
  unfold acDigit
  have := Nat.mod_lt (x/2^i) (by decide : 0<2)
  split <;> simp_all

theorem ac_part (x n : ℕ) :
    (∑ i ∈ range n, (2:ℤ)^i*acDigit x i)+2^n*((x/2^n:ℕ):ℤ)=x := by
  induction n with
  | zero => simp
  | succ i ih =>
    have step : acDigit x i+2*((x/2^(i+1):ℕ):ℤ)=((x/2^i:ℕ):ℤ) := by
      unfold acDigit
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      exact_mod_cast Nat.mod_add_div (x/2^i) 2
    rw [sum_range_succ,pow_succ (2:ℤ) i]
    linear_combination ih+(2:ℤ)^i*step

theorem ac_support (x L p : ℕ) :
    xerSupport L (acCoeff x p)=(xerMismatch x L p).image (fun i => p+i) := by
  ext i
  simp only [xerSupport,xerMismatch,mem_filter,mem_range,mem_image]
  by_cases hi : p≤ i
  · have diff : acCoeff x p i≠0 ↔ x.testBit (i-p)≠x.testBit i := by
      rw [acCoeff,if_pos hi,ac_bit,ac_bit,Nat.testBit_div_two_pow,Nat.sub_add_cancel hi]
      cases x.testBit (i-p) <;> cases x.testBit i <;> decide
    rw [diff]
    constructor
    · rintro ⟨il,ne⟩
      exact ⟨i-p,⟨by omega,by rwa [Nat.sub_add_cancel hi]⟩,by omega⟩
    rintro ⟨j,⟨jl,ne⟩,eq⟩
    exact ⟨by omega,by rwa [show i-p=j by omega,show i=j+p by omega]⟩
  rw [acCoeff,if_neg hi]
  constructor
  · exact fun h => (h.2 rfl).elim
  rintro ⟨j,_,eq⟩
  omega

theorem ac_coeff (x p i : ℕ) : |acCoeff x p i|≤2^p := by
  have lb : (1:ℤ)≤2^p := one_le_pow₀ (by decide)
  apply le_trans _ lb
  unfold acCoeff
  rw [ac_bit,ac_bit]
  split_ifs <;> norm_num

#print axioms ac_bit
#print axioms ac_part
#print axioms ac_support
#print axioms ac_coeff

end FiveSeedForest
