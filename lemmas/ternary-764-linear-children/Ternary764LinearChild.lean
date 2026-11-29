import Ternary764Uniform
import Mathlib.NumberTheory.Primorial
open Finset
namespace Ternary764

theorem child_over_cutoff {t d k M : ℕ} {S : Finset ℕ} (odd : Odd d)
    (H : Completion (binarySeed t d) k S)
    (cut : (1211+2*M)*(t+4)≤(8*2^t*d)*(t+3)) :
    ∃ r∈children (binarySeed t d).primeFactors,M<r := by
  let U := children (binarySeed t d).primeFactors
  by_contra! no
  have sub : U ⊆ (Finset.range (M+1)).filter Nat.Prime := by
    intro r rm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := no r rm;omega),Nat.prime_of_mem_primeFactors rm⟩
  have dvs := Finset.prod_dvd_prod_of_subset _ _ id sub
  have pr : (∏ r∈U,r)≤primorial M := Nat.le_of_dvd (primorial_pos M) dvs
  have small : 3^764*(∏r∈U,r)≤2^(1211+2*M) := by
    have both := Nat.mul_le_mul (show 3^764≤2^1211 by decide +kernel) (pr.trans (primorial_le_four_pow M))
    simpa only [pow_add,pow_mul,show 2^2=4 by decide] using both
  have upper := (binary_child_product odd H).trans (Nat.pow_le_pow_left small (t+4))
  have powb := Nat.pow_le_pow_right (by decide : 0<2) cut
  rw [←pow_mul] at upper
  rw [pow_mul 2 (8*2^t*d)] at powb
  have strict := Nat.pow_lt_pow_left (show 2^(8*2^t*d)<binarySeed t d by unfold binarySeed;omega)
    (show t+3≠0 by omega)
  exact (not_le_of_gt strict) (upper.trans powb)

theorem linear_child {t d k M : ℕ} {S : Finset ℕ} (odd : Odd d)
    (H : Completion (binarySeed t d) k S) (mass : 1211+2*M≤6*(2^t*d)) :
    ∃ q∈S, ∃ r∈S, q.Prime ∧ r.Prime ∧ M<r ∧ r<q ∧ q∣binarySeed t d ∧ r∣q+1 := by
  apply binary_child_witness odd H
  apply child_over_cutoff odd H
  calc
    _ ≤ (6*(2^t*d))*(t+4) := Nat.mul_le_mul_right _ mass
    _ ≤ (8*2^t*d)*(t+3) := by
      have cmp : 6*(t+4)≤8*(t+3) := by omega
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left (2^t*d) cmp

theorem explicit_child {t d k : ℕ} {S : Finset ℕ} (odd : Odd d)
    (H : Completion (binarySeed t d) k S) (large : 606≤3*(2^t*d)) :
    ∃ q∈S, ∃ r∈S, q.Prime ∧ r.Prime ∧ 3*(2^t*d)-606<r ∧ r<q ∧ q∣binarySeed t d ∧ r∣q+1 :=
  linear_child odd H (by omega)

theorem unbounded_children (M : ℕ) : ∃ P : ℕ, ∀ t d k : ℕ, Odd d → P<d → ∀ S : Finset ℕ,
    Completion (binarySeed t d) k S →
    ∃ q∈S, ∃ r∈S, q.Prime ∧ r.Prime ∧ M<r ∧ r<q ∧ q∣binarySeed t d ∧ r∣q+1 := by
  refine ⟨M+202,?_⟩
  intro t d k odd gd S H
  apply linear_child odd H
  have ge := Nat.le_mul_of_pos_left d (Nat.two_pow_pos t)
  omega
end Ternary764
