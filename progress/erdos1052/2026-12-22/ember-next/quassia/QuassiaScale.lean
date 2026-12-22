import PlumeriaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def qaLength (s : ℕ) := (2*s-21-3*(Nat.log 2 s+1))/6

theorem qa_log (t : ℕ) (large : 7≤t) : 16*(t+1)≤2^t := by
  induction t, large using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    omega

theorem qa_scale (large : 128≤s) :
    s/4≤qaLength s ∧ 6*qaLength s+21+3*(Nat.log 2 s+1)≤2*s := by
  have tp : 7≤Nat.log 2 s := Nat.le_log_of_pow_le (by decide) large
  have bd := (qa_log _ tp).trans (Nat.pow_log_le_self 2 (by omega : s≠0))
  unfold qaLength
  omega

theorem qa_budget (scale : 6*a+21+3*(Nat.log 2 s+1)≤2*s)
    (lower : 2^s≤e) : 2^(6*a+21)*s^3≤e^2 := by
  have upper := Nat.lt_pow_succ_log_self (by decide : 1<2) s
  calc
    _ ≤ 2^(6*a+21)*(2^(Nat.log 2 s+1))^3 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left upper.le 3)
    _ = 2^(6*a+21+3*(Nat.log 2 s+1)) := by rw [←pow_mul,mul_comm _ 3,←pow_add]
    _ ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide) scale
    _ ≤ e^2 := by rw [mul_comm 2 s,pow_mul];exact Nat.pow_le_pow_left lower 2

theorem qa_six (cost : E≤4*B*u) (limit : B^6≤e) (sq : u^2≤2*e*s)
    (budget : 2^(6*a+21)*s^3≤e^2) : 2^(a+1)*E≤e := by
  apply (Nat.pow_le_pow_iff_left (by decide : (6:ℕ)≠0)).mp
  calc
    _ ≤ (2^(a+1)*(4*B*u))^6 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ cost) 6
    _ = (2^a)^6*2^18*(B^6*(u^2)^3) := by rw [pow_succ];ring
    _ ≤ (2^a)^6*2^18*(e*(2*e*s)^3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul limit (Nat.pow_le_pow_left sq 3))
    _ = 2^(6*a+21)*s^3*e^4 := by rw [pow_add,mul_comm 6 a,pow_mul];ring
    _ ≤ e^2*e^4 := Nat.mul_le_mul_right _ budget
    _ = _ := by ring

#print axioms qa_log
#print axioms qa_scale
#print axioms qa_budget
#print axioms qa_six

end FiveSeedForest
