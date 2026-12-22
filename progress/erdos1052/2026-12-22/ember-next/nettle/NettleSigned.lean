import AcaciaSides
import Mathlib.Data.Int.ModEq

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nettle_product {b : ℕ → ℕ} (V : Finset ℕ)
    (each : ∀p∈V,∃z : ℤ,Int.ModEq ((2^h:ℕ):ℤ) (p:ℤ) z ∧ z.natAbs<2^b p) :
    ∃z : ℤ,Int.ModEq ((2^h:ℕ):ℤ) ((∏p∈V,p : ℕ):ℤ) z ∧
      ((V=∅ ∧ z=1) ∨ z.natAbs<2^(∑p∈V,b p)) := by
  induction V using Finset.induction_on with
  | empty => exact ⟨1,by simp,Or.inl ⟨rfl,rfl⟩⟩
  | @insert x T hx ih =>
    obtain ⟨r,hit,small⟩ := each x (mem_insert_self _ _)
    obtain ⟨z,link,cap⟩ := ih (fun i hi => each i (mem_insert_of_mem hi))
    refine ⟨r*z,?_,Or.inr ?_⟩
    · rw [prod_insert hx,Nat.cast_mul]
      exact hit.mul link
    rw [sum_insert hx,pow_add,Int.natAbs_mul]
    have le : z.natAbs≤2^(∑p∈T,b p) := by
      rcases cap with ⟨rfl,rfl⟩|lt
      · simp
      exact lt.le
    exact (Nat.mul_le_mul_left _ le).trans_lt (Nat.mul_lt_mul_of_pos_right small (by positivity))

theorem nettle_branch {Z : ℤ} (big : 2≤2^v) (le : Z=1 ∨ Z.natAbs<2^s) :
    (((2^v:ℕ):ℤ)*Z-1).natAbs<2^(v+s) := by
  rw [pow_add]
  rcases le with rfl|small
  · rw [mul_one]
    have := Nat.le_mul_of_pos_right (2^v) (show 0<2^s by positivity)
    omega
  have ab := Int.natAbs_sub_le (((2^v:ℕ):ℤ)*Z) 1
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] at ab
  have lt := Nat.mul_le_mul_left (2^v) (show Z.natAbs+1≤2^s by omega)
  rw [mul_add,mul_one] at lt
  omega

theorem nettle_budget (low : 2^(c-h)≤2^c-d) (hc : h≤c)
    (gap : (2^c-d)^2≤d*q) (cost : s+2*h≤c) : 2^s≤q := by
  have pos : 0<2^(c-h) := by positivity
  have le : d≤2^c := by omega
  have bound := ((Nat.pow_le_pow_left low 2).trans gap).trans (Nat.mul_le_mul_right q le)
  rw [←pow_mul] at bound
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^c by positivity)
  rw [←pow_add]
  exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : c+s≤(c-h)*2)) bound

#print axioms nettle_product
#print axioms nettle_branch
#print axioms nettle_budget

end FiveSeedForest
