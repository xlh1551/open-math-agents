import ValerianEndpoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

def wisteriaMajor : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => wisteriaMajor (n+1) + wisteriaMajor n +
      ∑ i ∈ range (n+1), wisteriaMajor (min i n)*wisteriaMajor (n-i)
termination_by n => n
decreasing_by all_goals omega

theorem wisteria_major (n : ℕ) : wisteriaMajor (n+2) =
    wisteriaMajor (n+1) + wisteriaMajor n +
      ∑ i ∈ range (n+1), wisteriaMajor i*wisteriaMajor (n-i) := by
  rw [wisteriaMajor]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem wisteria_abs (S : Finset ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ S, f i).natAbs≤∑ i ∈ S, (f i).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem wisteria_star (bound : ∀ i : ℕ, i≤n → (f i).natAbs≤wisteriaMajor i*L^i) :
    (ulmusStar f f n).natAbs ≤
      (∑ i ∈ range (n+1), wisteriaMajor i*wisteriaMajor (n-i))*L^n := by
  unfold ulmusStar
  rw [sum_mul]
  apply (wisteria_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Int.natAbs_mul]
  have aux := Nat.mul_le_mul (bound i le) (bound (n-i) (Nat.sub_le _ _))
  rwa [mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le le] at aux

#print axioms wisteria_major
#print axioms wisteria_abs
#print axioms wisteria_star

end FiveSeedForest
