import QuercusRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_ivy (m : ℕ) : (ivyWords m).card^2≤256*2^m := by
  have frac : 29^2≤(21:ℕ)^2*2 := by decide
  have cap := Nat.pow_le_pow_left (ivy_bound m) 2
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm m 2,pow_mul,pow_mul] at cap
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(21^2)^m)
  apply cap.trans
  apply (Nat.mul_le_mul_left (16^2) (Nat.pow_le_pow_left frac m)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem quercus_counts (lp : 0<l) (ap : 5≤a) (cap : 2^(a-1)≤R)
    (low : l≤(ivyWords (a-2)).card) (high : m≤2*(a-2)+2+Nat.log 2 l) :
    l^2≤128*R ∧ (ivyWords m).card^2≤256*R^2*l := by
  have eq : 2*(a-2)+2=(a-1)*2 := by omega
  constructor
  · have le := (Nat.pow_le_pow_left low 2).trans (quercus_ivy _)
    rw [show a-1=a-2+1 by omega,pow_succ] at cap
    omega
  have step := Nat.pow_le_pow_right (by decide : 0<2) high
  rw [eq,pow_add,pow_mul] at step
  have bound := step.trans (Nat.mul_le_mul (Nat.pow_le_pow_left cap 2)
    (Nat.pow_log_le_self 2 lp.ne'))
  rw [mul_assoc]
  exact (quercus_ivy m).trans (Nat.mul_le_mul_left 256 bound)

#print axioms quercus_ivy
#print axioms quercus_counts

end FiveSeedForest
