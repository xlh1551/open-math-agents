import LimoniumWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lmn_count (m : ℕ) (large : 4≤m) : 2*21^m*lmnCount m≤3*29^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m<8
    · interval_cases m <;> decide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤m)
    rw [lmnCount]
    calc
      _ = 21*(2*21^(m+3)*lmnCount (m+3))+21^4*(2*21^m*lmnCount m) := by ring
      _ ≤ 21*(3*29^(m+3))+21^4*(3*29^m) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (ih _ (by omega) (by omega)))
        (Nat.mul_le_mul_left _ (ih _ (by omega) (by omega)))
      _ ≤ 3*29^(m+4) := by rw [pow_add,pow_add];omega

theorem lmn_decay (i h : ℕ) :
    68*882^(i+1)*(3*lmnCount (2*i+20)*2^(h+i+1))≤41*2^(h+(23+2*i))*841^i := by
  have small : 68*882*9*29^20≤41*(2:ℕ)^23*21^20 := by decide
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(21:ℕ)^20)
  calc
    _ = 68*882*3*2^h*4^i*(2*21^(2*i+20)*lmnCount (2*i+20)) := by
      rw [pow_succ (882:ℕ),show (882:ℕ)=2*21^2 by decide,mul_pow,
        pow_succ (2:ℕ) (h+i),pow_add (2:ℕ) h,show (4:ℕ)=2^2 by decide,←pow_mul (2:ℕ) 2 i,pow_add (21:ℕ) (2*i),pow_mul (21:ℕ) 2 i]
      ring
    _ ≤ 68*882*3*2^h*4^i*(3*29^(2*i+20)) :=
      Nat.mul_le_mul_left _ (lmn_count _ (by omega))
    _ = (68*882*9*29^20)*(2^h*4^i*841^i) := by
      rw [pow_add (29:ℕ),pow_mul,show (29:ℕ)^2=841 by decide]
      ring
    _ ≤ (41*2^23*21^20)*(2^h*4^i*841^i) := Nat.mul_le_mul_right _ small
    _ = _ := by
      rw [pow_add (2:ℕ) h,pow_add (2:ℕ) 23,pow_mul,show (2:ℕ)^2=4 by decide]
      ring

#print axioms lmn_count
#print axioms lmn_decay

end FiveSeedForest
