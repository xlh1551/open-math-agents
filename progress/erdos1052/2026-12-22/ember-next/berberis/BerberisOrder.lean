import AsterAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem berberis_increment {x y z : ℚ} (xn : 0≤x) (yn : 0≤y) (le : x+y≤z) (k : ℕ) :
    (x+y)^(k+1) ≤ x^(k+1)+(k+1:ℚ)*(z^k*y) := by
  have zn : 0≤z := (add_nonneg xn yn).trans le
  induction k with
  | zero => simp
  | succ k ih =>
    have bound : (k+1:ℚ)*(z^k*y)*x ≤ (k+1:ℚ)*(z^k*y)*z :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right yn).trans le) (by positivity)
    have high := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg xn yn) le (k+1)) yn
    have aux := mul_le_mul_of_nonneg_right ih xn
    push_cast
    rw [pow_succ _ (k+1),pow_succ x (k+1),mul_add]
    apply (add_le_add aux high).trans
    rw [add_mul]
    apply (add_le_add (add_le_add le_rfl bound) le_rfl).trans
    exact le_of_eq (by ring)

theorem berberis_harmonic (n : ℕ) : 0≤aniseHarmonic n :=
  sum_nonneg fun _ _ => by positivity

theorem berberis_sorted (S : Finset ℕ) (pos : ∀n∈S,0<n) (k : ℕ) :
    (∑ n∈S,(1:ℚ)/n)^(k+1) ≤ (k+1:ℚ)*∑ b∈S,aniseHarmonic b^k*(1/b) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert b S lt ih =>
    have hn : b∉S := fun hb => (lt b hb).false
    have sub : insert b S ⊆ Icc 1 b := by
      intro a ha
      refine mem_Icc.mpr ⟨pos a ha,?_⟩
      rcases mem_insert.mp ha with rfl|h
      · exact le_rfl
      exact (lt _ h).le
    have le : (∑ n∈S,(1:ℚ)/n)+1/b ≤ aniseHarmonic b := by
      rw [add_comm,←sum_insert (f:=fun n : ℕ => (1:ℚ)/n) hn]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    have sn : 0 ≤ ∑ n∈S,(1:ℚ)/n := sum_nonneg fun _ _ => by positivity
    have aux := berberis_increment sn (by positivity : (0:ℚ)≤1/b) le k
    rw [sum_insert hn,sum_insert hn,mul_add,add_comm (1/(b:ℚ)),add_comm (_*(_^k*_))]
    exact aux.trans (add_le_add (ih (fun n h => pos n (mem_insert_of_mem h))) le_rfl)

#print axioms berberis_increment
#print axioms berberis_harmonic
#print axioms berberis_sorted

end FiveSeedForest
