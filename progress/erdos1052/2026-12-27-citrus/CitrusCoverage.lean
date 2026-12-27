import CitrusLists

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n q : ℕ} {S : Finset ℕ}

theorem cit_smooth (ps : List ℕ) (f : ℕ → ℕ) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, p.Prime) (hi : (∏ p ∈ ps.toFinset, p^f p) ≤ 8192) :
    (∏ p ∈ ps.toFinset, p^f p) ∈ cspSmooth 8192 1 ps := by
  induction ps with
  | nil => simp [cspSmooth]
  | cons p ps ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ ps.toFinset := by simpa using fresh
    rw [List.toFinset_cons, prod_insert miss] at hi ⊢
    have pp := pr p (by simp)
    have facts (s : ℕ) (h : s ∈ ps) := pr s (List.mem_cons_of_mem _ h)
    have pos : 0 < ∏ s ∈ ps.toFinset, s^f s :=
      prod_pos fun s sm => pow_pos (facts s (List.mem_toFinset.mp sm)).pos _
    have lb := Nat.le_mul_of_pos_left (∏ s ∈ ps.toFinset, s^f s) (pow_pos pp.pos (f p))
    rw [cspSmooth]
    exact List.mem_flatMap.mpr ⟨_, ih rest facts (lb.trans hi),
      csp_powers pp hi (csp_limit pp pos hi (by decide))⟩

theorem cit_cover {t : ℕ} (ht : t = 41 ∨ t = 53) (shape : S = crlLabels t)
    (h : cisEligible S q) (hi : q+1 ≤ 8192) : q ∈ citZ S := by
  let ps := 2 :: cspLabels t
  have nd : ps.Nodup ∧ ∀ p ∈ ps, p.Prime := by
    unfold ps
    rcases ht with rfl|rfl <;> decide
  have labels : S = (cspLabels t).toFinset := by
    rw [shape]
    ext p
    simp [crlLabels, cspLabels]
  have eq : q+1 = ∏ p ∈ ps.toFinset, p^((q+1).factorization p) := by
    rw [show ps.toFinset = insert 2 S by rw [labels, List.toFinset_cons]]
    refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).trans ?_
    apply prod_subset h.2.2.1
    intro p _ out
    have z : (q+1).factorization p = 0 := by
      by_contra ne
      exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using ne)
    rw [z, pow_zero]
  have hit : q+1 ∈ cspSmooth 8192 1 ps := by
    exact eq.symm ▸ cit_smooth ps (q+1).factorization nd.1 nd.2 (eq ▸ hi)
  obtain ⟨s, sm, dv⟩ := h.2.2.2
  rw [labels, List.mem_toFinset] at sm
  have test : ∀ y ∈ cspSmooth 8192 1 ps, (y-1)%6 = 1 →
      (∃ p ∈ cspLabels t, p ∣ y) → cspSieve (y-1) = true → y-1 ∈ citSelect S := by
    unfold ps
    rw [shape]
    rcases ht with rfl|rfl <;> decide +kernel
  exact List.mem_toFinset.mpr (test _ hit h.2.1 ⟨s, sm, dv⟩ (csp_sieve h.1))

theorem cit_hit (D : Data n S) {q : ℕ} (h : cisEligible S q) :
    q ∈ citZ S ∨ 8192 < q+1 := by
  rcases lt_or_ge 8192 (q+1) with gt|le
  · exact Or.inr gt
  left
  rcases D.shape with ht|ht
  · exact cit_cover (t := 41) (Or.inl rfl) ht h le
  exact cit_cover (t := 53) (Or.inr rfl) ht h le

#print axioms cit_smooth
#print axioms cit_cover
#print axioms cit_hit

end FiveSeedForest
