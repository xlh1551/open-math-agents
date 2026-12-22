import HibiscusArithmetic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_delta (H : NettleUpper e d f a j h q)
    (near : 3*(2^j-d+1)*2^h<8*2^j) :
    2≤a ∧ h≤a+1 ∧ ∃x, f=2^a+x ∧ 0<x ∧ Odd x ∧ x<2^(a+2-h) := by
  obtain ⟨x,eq,pos,_,_⟩ := nettle_delta H
  have ht := H.high
  have lt := H.below
  have rel : d*x=2^a*(2^j-d)+1 := by
    have df := H.df
    rw [H.split,pow_add,eq,mul_add,mul_comm d (2^a)] at df
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^a) lt.le
    omega
  have close : 2*2^j<3*d := by
    have := Nat.mul_le_mul_left (3*(2^j-d+1)) (Nat.pow_le_pow_right (by decide : 0<2) ht)
    omega
  have lim : x*2^h<2^(a+2) := by
    have low : 1≤2^a := by exact Nat.one_le_two_pow
    have le : d*x≤2^a*(2^j-d+1) := by rw [mul_add,mul_one];omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3*d))
    rw [pow_add]
    nlinarith only [Nat.mul_lt_mul_of_pos_right near (by positivity : 0<2^a),
      Nat.mul_le_mul_right (2^h) le,
      Nat.mul_le_mul_left (2^a) close.le]
  obtain ⟨high,cap⟩ := rose_exp pos lim
  have ev := dvd_pow_self 2 (by omega : a≠0)
  have two := dvd_pow_self 2 (by have := H.split;omega : e≠0)
  have odd : Odd (d*f) := Nat.odd_iff.mpr (by rw [H.df];omega)
  have of' := Nat.odd_iff.mp (Nat.odd_mul.mp odd).2
  exact ⟨by omega,by omega,x,eq,pos,Nat.odd_iff.mpr (by omega),cap⟩

#print axioms hibiscus_delta

end FiveSeedForest
