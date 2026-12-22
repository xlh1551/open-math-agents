import ZephyrProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zephyrDelta (p a x : ℕ) : ℚ := if x%p=a then 1 else 0

def zephyrMark (p g x : ℕ) : ℚ := zephyrDelta p 0 x + zephyrDelta p 4 (x*4+g)

def zephyrWeight (g p x : ℕ) : ℚ := 2/(p:ℚ)-zephyrMark p g x

theorem zephyr_delta_local (p a : ℕ) : ZephyrLocal p (zephyrDelta p a) := by
  intro x y eq
  unfold zephyrDelta
  rw [show x%p=y%p from eq]

theorem zephyr_periodic (g p : ℕ) : ZephyrLocal p (zephyrWeight g p) := by
  intro x y eq
  unfold zephyrWeight zephyrMark
  rw [zephyr_delta_local p 0 eq,zephyr_delta_local p 4 ((eq.mul_right 4).add_right g)]

theorem zephyr_delta_sum (lt : a<p) : ∑ x∈range p, zephyrDelta p a x = 1 := by
  calc
    _ = ∑ x∈range p, if x=a then (1:ℚ) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      unfold zephyrDelta
      rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    _ = _ := by simp [mem_range.mpr lt]

theorem zephyr_mark_sum (pp : p.Prime) (big : 4<p) (g : ℕ) :
    ∑ x∈range p, zephyrMark p g x = 2 := by
  have cop := pp.coprime_iff_not_dvd.mpr (show ¬p∣4 from fun h =>
    big.not_ge (Nat.le_of_dvd (by decide) h))
  unfold zephyrMark
  rw [sum_add_distrib,zephyr_affine pp.pos cop (zephyr_delta_local p 4) g,
    zephyr_delta_sum pp.pos,zephyr_delta_sum big]
  norm_num

#print axioms zephyr_delta_local
#print axioms zephyr_periodic
#print axioms zephyr_delta_sum
#print axioms zephyr_mark_sum

end FiveSeedForest
