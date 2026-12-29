import Vaccinium53Second

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {a b : ℕ} {X : Finset ℕ}

theorem vac_reject (bp : 0 < b) (test : vacReject a b = true) :
    ¬urtNear ((a:ℚ)/b) := by
  rintro ⟨k, low, high⟩
  have bq : (0:ℚ) < b := by exact_mod_cast bp
  have lo := (le_div_iff₀ bq).mp low
  have hi := (div_le_iff₀ bq).mp high
  have l : 2^k * (999919*b) ≤ 1000000*a := by
    have q : (2:ℚ)^k * (999919*b) ≤ 1000000*a := by linarith only [lo]
    exact_mod_cast q
  have h : 1000000*a ≤ 1000011*b*2^k := by
    have q : (1000000:ℚ)*a ≤ 1000011*b*2^k := by linarith only [hi]
    exact_mod_cast q
  have step := (Nat.le_div_iff_mul_le (show 0 < 999919*b by positivity)).mpr l
  have cmp := (Nat.le_log2 (show 1000000*a / (999919*b) ≠ 0 from
    (lt_of_lt_of_le (by positivity : 0 < 2^k) step).ne')).mpr step
  unfold vacReject at test
  exact (of_decide_eq_true test).not_ge
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) cmp)))

theorem vac_scan (rows : List VacRow)
    (valid : ∀ r ∈ rows, 0 < r.2.2 ∧ vacCoeff r.1 = (r.2.1 : ℚ) / r.2.2)
    (bp : 0 < b) (sub : X ⊆ (rows.map Prod.fst).toFinset)
    (test : vacScan rows a b = true) :
    ¬urtNear ((a:ℚ)/b * ∏ q ∈ X, vacCoeff q) := by
  induction rows generalizing a b X with
  | nil =>
    have empty : X = ∅ := by simpa using sub
    rw [empty, prod_empty, mul_one]
    exact vac_reject bp test
  | cons r rows ih =>
    have first := valid r (List.mem_cons_self ..)
    have rest : ∀ p ∈ rows, 0 < p.2.2 ∧ vacCoeff p.1 = (p.2.1 : ℚ) / p.2.2 :=
      fun p pm => valid p (List.mem_cons_of_mem _ pm)
    change (vacScan rows a b && vacScan rows (a*r.2.1) (b*r.2.2)) = true at test
    rw [Bool.and_eq_true] at test
    obtain ⟨skip, use⟩ := test
    simp only [List.map_cons, List.toFinset_cons] at sub
    by_cases hit : r.1 ∈ X
    · have cut : X.erase r.1 ⊆ (rows.map Prod.fst).toFinset := by
        intro q qm
        obtain ⟨ne, inside⟩ := mem_erase.mp qm
        exact (mem_insert.mp (sub inside)).resolve_left ne
      have no := ih rest (Nat.mul_pos bp first.1) cut use
      rw [Nat.cast_mul, Nat.cast_mul, ←div_mul_div_comm] at no
      rw [←mul_prod_erase X vacCoeff hit, first.2, ←mul_assoc]
      exact no
    have small : X ⊆ (rows.map Prod.fst).toFinset := by
      intro q qm
      exact (mem_insert.mp (sub qm)).resolve_left (fun eq => hit (eq ▸ qm))
    exact ih rest bp small skip

theorem vac_odd (X : Finset ℕ) :
    (∏ q ∈ X, aubOdd (crlLabels 53) {q}) = aubOdd (crlLabels 53) X := by
  unfold aubOdd
  rw [prod_comm]
  apply prod_congr rfl
  intro s _
  rw [ffw_charge X, Finset.prod_pow_eq_pow_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [ffw_charge, sum_singleton]

theorem vac_weight (z : ℕ) (X : Finset ℕ) :
    urtWeight z X = (3:ℚ) * z / llpRate z * ∏ q ∈ X, vacCoeff q := by
  unfold vacCoeff urtWeight urtP
  rw [prod_mul_distrib, ←Nat.cast_prod, vac_odd]
  ring

#print axioms vac_reject
#print axioms vac_scan
#print axioms vac_odd
#print axioms vac_weight

end FiveSeedForest
