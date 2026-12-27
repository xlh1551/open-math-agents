import CaspiaSmooth

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {a b t n q L H m : ℕ} {S : Finset ℕ} {xs : List ℕ}

-- Strip each support power. The remaining divisor still contains the two.
theorem csp_strip {ps : List ℕ} (nd : ps.Nodup)
    (spec : ∀ p ∈ ps, p.Prime ∧ p ≠ 2)
    (ap : 0 < a) (two : 2 ∣ a) (lim : a ≤ H) (cap : H ≤ 2^50)
    (div : a ∣ (∏ p ∈ ps.toFinset, crdPower n p)*b) :
    ∃ z : ℕ, 2 ∣ z ∧ z ∣ a ∧ z ∣ b ∧ a ∈ cspSmooth H z ps := by
  induction ps generalizing a with
  | nil =>
    simp only [List.toFinset_nil, prod_empty, one_mul] at div
    exact ⟨a, two, dvd_refl _, div, by simp [cspSmooth]⟩
  | cons p ps ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    obtain ⟨pr, ne⟩ := spec p (by simp)
    have miss : p ∉ ps.toFinset := by simpa using fresh
    rw [List.toFinset_cons, prod_insert miss, mul_assoc, crdPower] at div
    obtain ⟨j, y, eq, dy⟩ := csp_peel pr div
    rw [eq] at two ap lim ⊢
    have yp := Nat.pos_of_mul_pos_left ap
    have co := (Nat.coprime_two_left.mpr (pr.odd_of_ne_two ne)).pow_right j
    have low := (Nat.le_mul_of_pos_left y (pow_pos pr.pos j)).trans lim
    obtain ⟨z, ev, yz, bz, mem⟩ :=
      ih rest (fun s sm => spec s (List.mem_cons_of_mem _ sm)) yp
        (co.dvd_of_dvd_mul_left two) low dy
    refine ⟨z, ev, dvd_mul_of_dvd_right yz _, bz, ?_⟩
    rw [cspSmooth]
    exact List.mem_flatMap.mpr ⟨y, mem, csp_powers pr lim (csp_limit pr yp lim cap)⟩

theorem csp_options (ht : t = 41 ∨ t = 53) (shape : S = crlLabels t)
    (spec : ∀ p ∈ xs.toFinset, p.Prime ∧ p ≠ 2)
    (qp : q.Prime) (out : q ∉ S) (res : q%6 = 1)
    (lo : L < q+1) (hi : q+1 ≤ H) (cap : H ≤ 2^50)
    (div : q+1 ∣ 2^m*((∏ s ∈ S, crdPower n s)*∏ p ∈ xs.toFinset \ S, p)) :
    ∃ i : ℕ, 0 < i ∧ 2^i ∣ q+1 ∧ q+1 ∈ cspOptions t xs L H i := by
  have labels : S = (cspLabels t).toFinset := by
    rw [shape]
    ext s
    simp [crlLabels, cspLabels]
  have facts : (cspLabels t).Nodup ∧ ∀ p ∈ cspLabels t, p.Prime ∧ p ≠ 2 := by
    rcases ht with rfl|rfl <;> decide
  have peel : q+1 ∣ (∏ p ∈ (cspLabels t).toFinset, crdPower n p)*
      (2^m*∏ p ∈ xs.toFinset \ S, p) := by
    rw [←labels, mul_left_comm]
    exact div
  obtain ⟨z, ev, yz, bz, mem⟩ := csp_strip facts.1 facts.2
    (Nat.succ_pos q) (by omega) hi cap peel
  have zp := Nat.pos_of_dvd_of_pos yz (Nat.succ_pos q)
  obtain ⟨i, X, sub, eq⟩ :=
    aur_extract (fun p h => spec p (mem_sdiff.mp h).1) zp bz
  have incl : X ⊆ xs.toFinset := fun _ h => (mem_sdiff.mp (sub h)).1
  have ip : 0 < i := by
    by_contra! iz
    rw [eq, show i = 0 by omega, pow_zero, one_mul] at ev
    have co : Nat.Coprime 2 (∏ p ∈ X, p) :=
      Nat.coprime_prod_right_iff.mpr fun p h =>
        Nat.coprime_two_left.mpr
          ((spec p (incl h)).1.odd_of_ne_two (spec p (incl h)).2)
    exact Nat.prime_two.coprime_iff_not_dvd.mp co ev
  have bound : (∏ p ∈ X, p) ≤ H/2^i := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos i), mul_comm, ←eq]
    exact (Nat.le_of_dvd (Nat.succ_pos q) yz).trans hi
  have products := avn_products (fun p h => (spec p h).1.pos) incl bound
  have pay : 2^i ∣ q+1 := dvd_trans (by rw [eq]; exact dvd_mul_right _ _ : 2^i ∣ z) yz
  refine ⟨i, ip, pay, List.mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [eq] at mem
    exact List.mem_flatMap.mpr ⟨_, products, mem⟩
  · have a : q ≠ 19 := fun h => out (by rw [h, shape]; simp [crlLabels])
    have b : q ≠ 79 := fun h => out (by rw [h, shape]; simp [crlLabels])
    simp [lo, res, a, b, csp_sieve qp]

#print axioms csp_strip
#print axioms csp_options

end FiveSeedForest
