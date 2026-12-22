import YlangStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ylang_scale (step : YlangStep D a) (E : ℕ) (lo : 2^j ≤ i) (hi : i < 2^(j+1)) :
    a+j ≤ Nat.log 2 (E+D*i) ∧ Nat.log 2 (E+D*2^j) ≤ Nat.log 2 (E+D*i) ∧
    Nat.log 2 (E+D*i) ≤ Nat.log 2 (E+D*2^j)+1 := by
  obtain ⟨o,odd,eq⟩ := step
  have op : 1 ≤ o := by have := Nat.odd_iff.mp odd; omega
  have base : 2^a ≤ D := by rw [eq]; exact Nat.le_mul_of_pos_right _ op
  have dp : 0 < D := lt_of_lt_of_le (by positivity) base
  have lower : 2^(a+j) ≤ E+D*i := by
    rw [pow_add]
    exact (Nat.mul_le_mul base lo).trans (Nat.le_add_left _ _)
  refine ⟨Nat.le_log_of_pow_le (by decide) lower,
    Nat.log_mono_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ lo) _),?_⟩
  have up := Nat.mul_lt_mul_of_pos_left hi dp
  rw [pow_succ,←mul_assoc] at up
  have cap := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (E+D*2^j)
  have pos := lt_of_lt_of_le (by positivity) lower
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow pos.ne'
  rw [pow_succ (2:ℕ) (Nat.log 2 (E+D*2^j)+1)]
  omega

def ylangKey (r a k : ℕ) := 2^(r-min a r)+k/2^(min a r+1)

theorem ylang_key (size : k < 2^(r+1)) (le : r ≤ b) (a : ℕ) :
    Nat.log 2 (ylangKey r a k) = r-min a r ∧ ylangKey r a k < 2^(b-min a b+1) := by
  have low : 2^(r-min a r) ≤ ylangKey r a k := Nat.le_add_right _ _
  have high : ylangKey r a k < 2^(r-min a r+1) := by
    have cut : k/2^(min a r+1) < 2^(r-min a r) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(min a r+1))).mpr
      rwa [←pow_add,show r-min a r+(min a r+1)=r+1 by omega]
    unfold ylangKey
    rw [pow_succ (2:ℕ) (r-min a r)]
    omega
  have pos := lt_of_lt_of_le (by positivity) low
  have up := Nat.log_lt_of_lt_pow pos.ne' high
  exact ⟨Nat.le_antisymm (Nat.le_of_lt_succ up) (Nat.le_log_of_pow_le (by decide) low),
    high.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

#print axioms ylang_scale
#print axioms ylang_key

end FiveSeedForest
