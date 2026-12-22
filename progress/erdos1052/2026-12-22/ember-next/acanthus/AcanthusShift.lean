import AcanthusBits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def acInitial (x p : ℕ) : ℤ := ((x%2^p:ℕ):ℤ)

theorem ac_sum (x n p : ℕ) :
    (∑ i ∈ range (p+n), (2:ℤ)^i*acCoeff x p i)=
    2^p*((∑ i ∈ range n, (2:ℤ)^i*acDigit x i)-
      ∑ i ∈ range n, (2:ℤ)^i*acDigit (x/2^p) i) := by
  have z : (∑ i ∈ range p, (2:ℤ)^i*acCoeff x p i)=0 := by
    apply sum_eq_zero
    intro i hi
    have lt := mem_range.mp hi
    rw [acCoeff,if_neg (not_le_of_gt lt),mul_zero]
  rw [sum_range_add,z,zero_add,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [acCoeff,if_pos (by omega : p≤p+i),Nat.add_sub_cancel_left,pow_add]
  ring

theorem ac_cong (x : ℕ) (hp : p≤L) :
    (2:ℤ)^L∣(2^p-1)*x-xerPartial (-acInitial x p) (acCoeff x p) L := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold xerPartial
  rw [ac_sum]
  have eq : acInitial x p+2^p*((x/2^p:ℕ):ℤ)=x := by
    unfold acInitial
    exact_mod_cast Nat.mod_add_div x (2^p)
  refine ⟨((x/2^n:ℕ):ℤ)-((x/2^p/2^n:ℕ):ℤ),?_⟩
  rw [pow_add]
  linear_combination eq-(2:ℤ)^p*(ac_part x n)+(2:ℤ)^p*(ac_part (x/2^p) n)

theorem ac_bounds (x : ℕ) (hp : 0<p) :
    (1:ℤ)≤2^p-1 ∧ ((2:ℤ)^p-1)%2=1 ∧ |(2:ℤ)^p-1|≤2^p ∧
    |-acInitial x p|≤2^p ∧ |acInitial x p|≤2^p ∧ |acInitial x p-(2^p-1)|≤2^p := by
  have cap : acInitial x p<2^p := by
    unfold acInitial
    exact_mod_cast Nat.mod_lt x (by positivity : 0<2^p)
  have nonneg : 0≤acInitial x p := by unfold acInitial;positivity
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [pow_succ] at cap ⊢
  have pos : (0:ℤ)<2^k := by positivity
  rw [abs_neg]
  simp only [abs_le]
  omega

#print axioms ac_sum
#print axioms ac_cong
#print axioms ac_bounds

end FiveSeedForest
