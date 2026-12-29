import Verbena53Block19

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {a d : ℕ} {b : Bool} {Z X Y : Finset ℕ}

/-- If the lower bound is possible, the largest admissible shift for
that bound is the most permissive one for the upper bound. -/
theorem vrb_reject (dp : 0 < d) (test : vrbReject b a d = true) :
    ¬valNear b ((a:ℚ)/d) := by
  rintro ⟨k, low, high⟩
  have dq : (0:ℚ) < d := by exact_mod_cast dp
  have lo := (le_div_iff₀ dq).mp low
  have hi := (div_le_iff₀ dq).mp high
  have l : 2^k * (valLo b*d) ≤ 1000000*a := by
    have q : (2:ℚ)^k * (valLo b*d) ≤ 1000000*a := by linarith only [lo]
    exact_mod_cast q
  have h : 1000000*a ≤ 1000011*d*2^k := by
    have q : (1000000:ℚ)*a ≤ 1000011*d*2^k := by linarith only [hi]
    exact_mod_cast q
  have pos : 0 < valLo b := by cases b <;> decide
  have step := (Nat.le_div_iff_mul_le (Nat.mul_pos pos dp)).mpr l
  have cmp := (Nat.le_log2 (show 1000000*a / (valLo b*d) ≠ 0 from
    (lt_of_lt_of_le (by positivity : 0 < 2^k) step).ne')).mpr step
  unfold vrbReject at test
  exact (of_decide_eq_true test).not_ge
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) cmp)))

theorem vrb_scan (rows : List VacRow)
    (valid : ∀ r ∈ rows, 0 < r.2.2 ∧ vacCoeff r.1 = (r.2.1 : ℚ) / r.2.2)
    (dp : 0 < d) (sub : X ⊆ (rows.map Prod.fst).toFinset)
    (test : vrbScan b Z rows a d Y = true)
    (near : valNear b ((a:ℚ)/d * ∏ q ∈ X, vacCoeff q)) :
    (Z, X ∪ Y) ∈ vrbAllowed b := by
  induction rows generalizing a d X Y with
  | nil =>
    have empty : X = ∅ := by simpa using sub
    rw [empty, prod_empty, mul_one] at near
    rw [empty, empty_union]
    change (vrbReject b a d || decide ((Z,Y) ∈ vrbAllowed b)) = true at test
    rw [Bool.or_eq_true] at test
    exact of_decide_eq_true (test.resolve_left
      (fun bad => vrb_reject dp bad near))
  | cons r rows ih =>
    have first := valid r (List.mem_cons_self ..)
    have rest : ∀ p ∈ rows, 0 < p.2.2 ∧ vacCoeff p.1 = (p.2.1 : ℚ) / p.2.2 :=
      fun p pm => valid p (List.mem_cons_of_mem _ pm)
    change (vrbScan b Z rows a d Y &&
      vrbScan b Z rows (a*r.2.1) (d*r.2.2) (insert r.1 Y)) = true at test
    rw [Bool.and_eq_true] at test
    obtain ⟨skip, use⟩ := test
    simp only [List.map_cons, List.toFinset_cons] at sub
    by_cases hit : r.1 ∈ X
    · have cut : X.erase r.1 ⊆ (rows.map Prod.fst).toFinset := by
        intro q qm
        obtain ⟨ne, inside⟩ := mem_erase.mp qm
        exact (mem_insert.mp (sub inside)).resolve_left ne
      have eq : X.erase r.1 ∪ insert r.1 Y = X ∪ Y := by
        rw [union_insert, ←insert_union, insert_erase hit]
      rw [←eq]
      apply ih rest (Nat.mul_pos dp first.1) cut use
      rw [Nat.cast_mul, Nat.cast_mul, ←div_mul_div_comm]
      rw [←mul_prod_erase X vacCoeff hit, first.2, ←mul_assoc] at near
      exact near
    have small : X ⊆ (rows.map Prod.fst).toFinset := by
      intro q qm
      exact (mem_insert.mp (sub qm)).resolve_left (fun eq => hit (eq ▸ qm))
    exact ih rest dp small skip near

theorem vrb_join (r : VacRow) (rs : List VacRow)
    (skip : vrbScan b Z rs a d Y = true)
    (take : vrbScan b Z rs (a*r.2.1) (d*r.2.2) (insert r.1 Y) = true) :
    vrbScan b Z (r :: rs) a d Y = true := by
  change (vrbScan b Z rs a d Y &&
    vrbScan b Z rs (a*r.2.1) (d*r.2.2) (insert r.1 Y)) = true
  rw [Bool.and_eq_true]
  exact ⟨skip, take⟩

#print axioms vrb_reject
#print axioms vrb_scan
#print axioms vrb_join

end FiveSeedForest
