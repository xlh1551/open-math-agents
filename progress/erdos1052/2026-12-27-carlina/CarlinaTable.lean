import CarlinaSupport

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

def crlTable (t : ℕ) : List (ℕ × ℕ) :=
  if t = 41 then [
    (1331, 11),(2057, 12),(2299, 12),(3179, 12),(3553, 12),(3971, 12),
    (4913, 13),(4961, 13),(5491, 13),(6137, 13),(7667, 13),(8569, 14),
    (9559, 14),(11849, 14),(13243, 14),(14773, 14),(14801, 14),(16511, 15),
    (18491, 15),(22831, 15),(25517, 15),(28577, 15),(31939, 15),(35629, 16),
    (55063, 16),(61541, 16),(68651, 17),(68921, 17),(106097, 17),(132799, 18),
    (255881, 18)]
  else [
    (1331, 11),(2057, 12),(2299, 12),(3179, 12),(3553, 12),(3971, 12),
    (4913, 13),(5491, 13),(6137, 13),(6413, 13),(9559, 14),(9911, 14),
    (11077, 14),(14773, 14),(15317, 14),(16511, 15),(17119, 15),(19133, 15),
    (22831, 15),(25517, 15),(30899, 15),(46057, 16),(47753, 16),(53371, 16),
    (68651, 17),(71179, 17),(79553, 17),(106097, 17),(148877, 18),(221911, 18),
    (330773, 19)]

def crlLabels (t : ℕ) : Finset ℕ := {11, 17, 19, t, 79}

theorem crl_lookup {t : ℕ} (ht : t = 41 ∨ t = 53) :
    ∀ z ∈ crlLabels t, z%3 = 2 → ∀ u ∈ crlLabels t, ∀ v ∈ crlLabels t,
      (z*u*v, Nat.log2 (z*u*v)+1) ∈ crlTable t := by
  rcases ht with rfl|rfl <;> decide

theorem crl_start (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3) :
    let T := sourceForest n S 2
    let M := aubOdd S T
    let m := padicValNat 2 n + 1 - charge T 2
    ∃ t : ℕ, (t = 41 ∨ t = 53) ∧ S = crlLabels t ∧ (M, m) ∈ crlTable t := by
  intro T M m
  obtain ⟨t, ht, shape⟩ : ∃ t : ℕ, (t = 41 ∨ t = 53) ∧ S = crlLabels t := by
    rcases D.shape with h|h
    · exact ⟨41, Or.inl rfl, h⟩
    exact ⟨53, Or.inr rfl, h⟩
  obtain ⟨z, zm, res, u, um, v, vm, prod⟩ := crl_price D large cost
  rw [shape] at zm um vm
  have pair := crl_lookup ht z zm res u um v vm
  change M = z*u*v at prod
  rw [←prod] at pair
  obtain ⟨lo, hi⟩ : M < 2^m ∧ 2^m < 2*M := crs_price D
  have nz : M ≠ 0 := by omega
  have up : Nat.log2 M < m := lt_of_not_ge fun h => lo.not_ge ((Nat.le_log2 nz).mp h)
  have low : m < Nat.log2 M+2 := by
    have cut : M < 2^(Nat.log2 M+1) := lt_of_not_ge fun h =>
      (Nat.lt_succ_self _).not_ge ((Nat.le_log2 nz).mpr h)
    apply (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    rw [pow_succ' 2 (Nat.log2 M+1)]
    exact hi.trans (Nat.mul_lt_mul_of_pos_left cut (by decide))
  exact ⟨t, ht, shape, by rw [show m = Nat.log2 M+1 by omega]; exact pair⟩

#print axioms crl_lookup
#print axioms crl_start

end FiveSeedForest
