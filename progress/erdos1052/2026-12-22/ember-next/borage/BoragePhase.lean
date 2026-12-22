import BorageDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem borage_low (ot : t%2=1) : 2^k*t ≡ 2^k [MOD 2^(k+1)] := by
  rw [pow_succ]
  simpa using (show t ≡ 1 [MOD 2] from ot).mul_left' (2^k)

theorem borage_zero (lt : k<l) : 2^l ≡ 0 [MOD 2^(k+1)] :=
  (pow_dvd_pow 2 (show k+1≤l from lt)).modEq_zero_nat

theorem borage_difference (ne : a≠b) (ot : t%2=1) (m : ℕ) (eq : m=min a b)
    (r : x+2^a ≡ 2^b*t [MOD 2^(m+1)]) : x ≡ 2^m [MOD 2^(m+1)] := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [eq,min_eq_left h.le] at r ⊢
    have zero := (borage_zero h).mul_right t
    rw [zero_mul] at zero
    apply Nat.ModEq.add_right_cancel' (2^a)
    rw [←mul_two (2^a),←pow_succ]
    exact (r.trans zero).trans (dvd_refl _).zero_modEq_nat
  rw [eq,min_eq_right h.le] at r ⊢
  apply Nat.ModEq.add_right_cancel (borage_zero h)
  rw [add_zero]
  exact r.trans (borage_low ot)

theorem borage_shift (ix : Ivy D) (pos : 1≤v) (eq : D=2^v*X) : Ivy X := by
  apply lantana_cut ix (i:=v-1)
  rw [eq,show 2^v=2^(v-1)*2 by rw [←pow_succ,Nat.sub_add_cancel pos],mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity)]

theorem borage_phase (ix : Ivy D) (pos : 1≤v) (eq : D=2^v*X) (le : v≤a)
    (md : D+2^v ≡ 2^a [MOD 2^(a+1)]) : (a-v)%4=0 := by
  apply aconite_ones (borage_shift ix pos eq)
  apply Nat.ModEq.mul_left_cancel' (by positivity : 2^v≠0)
  rw [mul_add,mul_one,←eq,←pow_add,←pow_add,←add_assoc,Nat.add_sub_of_le le]
  exact md

#print axioms borage_low
#print axioms borage_zero
#print axioms borage_difference
#print axioms borage_shift
#print axioms borage_phase

end FiveSeedForest
