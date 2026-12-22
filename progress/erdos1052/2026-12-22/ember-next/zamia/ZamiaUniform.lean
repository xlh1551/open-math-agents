import ZamiaResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zamia_long (E : ℕ) (high : 83 ≤ Nat.log 2 N) :
    Nat.log 2 N*(zamiaInterval E N).card ≤ 10*N := by
  let L := (N+5)/6
  let F := E+(7-E%6)%6
  have np : N≠0 := by intro eq; simp [eq] at high
  have huge := (Nat.pow_le_pow_right (by decide : 0<2) high).trans (Nat.pow_log_le_self 2 np)
  have lp : 2^80≤L := by unfold L; omega
  have big := Nat.le_log_of_pow_le (by decide : 1<2) lp
  have cut : N < 2^(Nat.log 2 L+1+3) := by
    rw [pow_add _ _ 3]
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) L
    have h : N ≤ 6*L := by unfold L; omega
    omega
  have step := Nat.log_lt_of_lt_pow np cut
  have wide : Nat.log 2 N ≤ Nat.log 2 L+3 := by omega
  have sub : (zamiaInterval E N).card ≤ (zamiaIndices F 6 L).card := zamia_restrict E N
  apply (Nat.mul_le_mul wide sub).trans
  rw [add_mul]
  have := zamia_six_step F big
  have := zamia_basic F 6 L
  have : 6*L ≤ N+5 := by unfold L; omega
  omega

theorem zamia_uniform (E N : ℕ) :
    Nat.log 2 N*(zamiaInterval E N).card ≤ 14*N := by
  by_cases large : 83 ≤ Nat.log 2 N
  · exact (zamia_long E large).trans (Nat.mul_le_mul_right _ (by decide))
  by_cases small : N < 512
  · rw [zamia_card]
    have le : Nat.log 2 N ≤ 14 := by
      by_cases zero : N=0
      · simp [zero]
      have := Nat.log_lt_of_lt_pow zero (show N < 2^9 by omega)
      omega
    exact Nat.mul_le_mul le (zamia_basic _ _ _)
  have le := (zamia_restrict E N).trans (zamia_basic _ _ _)
  exact (Nat.mul_le_mul (by omega : Nat.log 2 N ≤ 82) le).trans (by omega)

theorem zamia_banach (k N : ℕ) (large : 2^(14*k) ≤ N) (E : ℕ) :
    k*(zamiaInterval E N).card ≤ N := by
  have le := Nat.le_log_of_pow_le (by decide : 1<2) large
  have bound := (Nat.mul_le_mul_right (zamiaInterval E N).card le).trans (zamia_uniform E N)
  rw [mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (by decide)

#print axioms zamia_long
#print axioms zamia_uniform
#print axioms zamia_banach

end FiveSeedForest
