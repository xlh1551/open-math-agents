import VioletWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem violet_count (t : ℕ) : 21^t*(violetSet t).card≤16*29^t := by
  induction t with
  | zero =>
    rw [violetSet]
    exact (Nat.mul_le_mul_left _ card_image_le).trans ((ivy_count 0).trans (by decide))
  | succ t ih =>
    have le : (violetSet (t+1)).card≤(violetSet t).card+(ivyBase (t+1)).card := by
      rw [violetSet]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    apply (Nat.mul_le_mul_left _ le).trans
    rw [mul_add]
    apply (Nat.add_le_add_left (ivy_count (t+1)) _).trans
    rw [pow_succ,pow_succ,mul_right_comm]
    omega

noncomputable def violetBand (M : ℕ) := laurelBand M (violetSet (2*Nat.log 2 M))

theorem violet_card (size : 3≤M) (le : 2*Nat.log 2 M≤M) :
    (violetBand M).card^16≤2^96*M^15 := by
  let s := Nat.log 2 M
  have bd : (violetBand M).card≤4*(violetSet (2*s)).card :=
    magnolia_wide_card size _ (fun q hq => (violet_set_small hq).le.trans
      (Nat.pow_le_pow_right (by decide) le))
  have up : 21^(2*s)*(violetBand M).card≤64*29^(2*s) := by
    nlinarith only [Nat.mul_le_mul_left (21^(2*s)) bd,violet_count (2*s)]
  have frac : 29^32≤(21:ℕ)^32*2^15 := by decide
  have step := Nat.pow_le_pow_left up 16
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,show 2*s*16=32*s by ring,pow_mul,pow_mul] at step
  have lim : 2^s≤M := Nat.pow_log_le_self 2 (show M≠0 by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(21^32)^s)
  apply step.trans
  apply (Nat.mul_le_mul_left (64^16) (Nat.pow_le_pow_left frac s)).trans
  rw [mul_pow,←pow_mul (2:ℕ) 15 s,mul_comm 15 s,pow_mul (2:ℕ) s,
    show (64:ℕ)^16=2^96 by decide,mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim 15))

#print axioms violet_count
#print axioms violet_card

end FiveSeedForest
