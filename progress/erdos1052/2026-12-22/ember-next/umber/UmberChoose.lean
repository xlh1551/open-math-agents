import TansyUpper
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- Local factorial exclusion for the primes in the upper half of an interval. -/
theorem umber_factorial (hp : p.Prime) (lt : n<p) : ¬p∣n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ,hp.dvd_mul]
    exact fun h => h.elim (fun dv => lt.not_ge (Nat.le_of_dvd (Nat.succ_pos _) dv))
      (ih (by omega))

theorem umber_choose (hp : p.Prime) (le : p≤M) (hi : (M+1)/2<p) :
    p∣M.choose (M/2) := by
  have h := Nat.dvd_factorial hp.pos le
  rw [←Nat.choose_mul_factorial_mul_factorial (show M/2≤M by omega),hp.dvd_mul,hp.dvd_mul] at h
  exact (h.resolve_right (umber_factorial hp (by omega))).resolve_right (umber_factorial hp (by omega))

theorem umber_central (M : ℕ) : M.choose (M/2)≤2^(2*(M/2)) := by
  rcases Nat.even_or_odd M with ⟨n,eq⟩|⟨n,eq⟩
  · rw [show 2*(M/2)=M by omega]
    exact Nat.choose_le_two_pow _ _
  rw [show M/2=n by omega,eq,pow_mul]
  exact Nat.choose_middle_le_pow _

theorem umber_product {P : Finset ℕ} (h : ∀ p∈P, p.Prime ∧ 2^b<p) :
    2^(b*P.card)≤∏ p∈P,p := by
  rw [pow_mul,←prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (h p hp).2.le)

#print axioms umber_factorial
#print axioms umber_choose
#print axioms umber_central
#print axioms umber_product

end FiveSeedForest
