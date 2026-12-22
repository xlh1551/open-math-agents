import ZephyrDivisors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def zephyrSurvivors (N D g : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun x => ∀p≤D,Nat.Prime p → 4<p → g%p≠4 → ZephyrAvoids g (x+1) p

theorem zephyr_sieve (pos : 0<D) (size : D^4≤N) (g : ℕ) :
    ((zephyrSurvivors N D g).card:ℚ)*(∑ b∈zephyrDivisors D g,zephyrMass b) ≤ 2*N := by
  refine zephyr_bound (g:=g) (A:=zephyrSurvivors N D g) (B:=zephyrDivisors D g)
    (filter_subset _ _) (filter_subset _ _) ?_ ?_ (zephyr_one pos g) size
  · intro b hb
    obtain ⟨_,square,co⟩ := mem_filter.mp hb
    exact ⟨square,zephyr_valid co⟩
  intro x hx
  exact (mem_filter.mp hx).2

#print axioms zephyr_sieve

end FiveSeedForest
