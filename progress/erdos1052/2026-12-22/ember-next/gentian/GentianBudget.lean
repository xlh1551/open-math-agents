import FigwortWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gt_slots (log : t=Nat.log 2 s) (large : 128≤s) :
    7≤t ∧ 3*(7+5*t)≤s ∧ 8*(abSlots s+2)≤7*t := by
  have lo : 7≤t := by rw [log]; exact Nat.le_log_of_pow_le (by decide) large
  have step : ∀ n : ℕ, 7≤n → 3*(7+5*n)≤2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ];omega
  have bound : 2^t≤s := by rw [log];exact Nat.pow_log_le_self _ (by omega)
  exact ⟨lo,(step t lo).trans bound,(ab_compare log large).1⟩

theorem gt_budget (log : t=Nat.log 2 s) (large : 128≤s)
    (few : 32*t*m<s^2) (limit : p^2≤e) :
    ((m+1)*p)^2≤2^(4*t-8)*e := by
  have lo := (gt_slots log large).1
  have small : 64*(m+1)≤s^2 := by
    have base := Nat.mul_le_mul_right m (show 224≤32*t by omega)
    have sqr := Nat.pow_le_pow_left large 2
    norm_num at sqr
    omega
  have next : s<2^(t+1) := by rw [log];exact Nat.lt_pow_succ_log_self (by decide) s
  have le : m+1≤2^(2*t-4) := by
    have y := Nat.pow_le_pow_left next.le 2
    rw [←pow_mul,show (t+1)*2=6+(2*t-4) by omega,pow_add] at y
    norm_num at y
    omega
  have cnt := Nat.pow_le_pow_left le 2
  rw [←pow_mul,show (2*t-4)*2=4*t-8 by omega] at cnt
  rw [mul_pow]
  exact Nat.mul_le_mul cnt limit

#print axioms gt_slots
#print axioms gt_budget

end FiveSeedForest
