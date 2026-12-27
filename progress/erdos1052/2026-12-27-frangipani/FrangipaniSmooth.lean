import FeverfewComplete
import FleabaneComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- Common paid selection for all three binary price systems, in
nondecreasing order of outside prices. -/
def fgpPaid : List ℕ := [
  37,43,67,157,211,151,271,241,373,577,607,631,
  967,1087,1291,2311,1801,3391,4027,3001,2887,3343,5167,4597,
  4663,5323,7207,16747,12007,11551,10111,13903,22153,16111,24547,13567,
  21487,57037,32911,49927,53503,74623,184831]

def fgpOther : List ℕ := [
  76471,78607,102607,115327,117127,136951,142357,208657,237157,241603,245071,257791,
  279751,318211,354463,392767,408271,432343,487387,494383,561373,569431,650011,702847,
  730591,739327,867577,995587]

def fgpDivs : List ℕ := [
  5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,79,89,103,107,113,149,167,
  173,179,193,197,199,211,223,229,251,257,269,317,409,421,449,499,569,593,617]

def fgpFree : Finset ℕ := {7,127,8191}
def fgpKeys : Finset ℕ := fgpPaid.toFinset ∪ fgpFree

theorem fgp_size : fgpPaid.length = 43 ∧ fgpPaid.Nodup ∧
    Disjoint fgpPaid.toFinset fgpFree ∧ fgpKeys.card = 46 := by decide +kernel

theorem fgp_smooth (ps : List ℕ) (f : ℕ → ℕ) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, p.Prime) (hi : (∏ p ∈ ps.toFinset, p^f p) ≤ 1000000) :
    (∏ p ∈ ps.toFinset, p^f p) ∈ cspSmooth 1000000 1 ps := by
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

/-- Among 631 smooth shifts, 248 meet the residue and paid-label tests.
The 177 unlisted candidates have explicit proper divisors. -/
theorem fgp_sieve : ∀ y ∈ cspSmooth 1000000 1 [2,11,17,19,53,79],
    (y-1)%6 = 1 → (∃ s ∈ [11,17,19,53,79], s ∣ y) →
    y-1 ∈ fgpPaid ∨ y-1 ∈ fgpOther ∨
    (∃ d ∈ fgpDivs, 2 ≤ d ∧ d < y-1 ∧ d ∣ y-1) := by
  decide +kernel

theorem fgp_cover {q : ℕ} (pr : q.Prime) (rem : q%6 = 1)
    (supp : (q+1).primeFactors ⊆ insert 2 (crlLabels 53))
    (paid : ∃ s ∈ crlLabels 53, s ∣ q+1) (small : q+1 ≤ 1000000)
    (miss : q ∉ fgpKeys) : q ∈ fgpOther := by
  let ps : List ℕ := [2,11,17,19,53,79]
  have eq : q+1 = ∏ p ∈ ps.toFinset, p^((q+1).factorization p) := by
    rw [show ps.toFinset = insert 2 (crlLabels 53) by decide]
    refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).trans ?_
    apply prod_subset supp
    intro p _ out
    have z : (q+1).factorization p = 0 := by
      by_contra ne
      exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using ne)
    rw [z, pow_zero]
  have hit : q+1 ∈ cspSmooth 1000000 1 ps := by
    exact eq.symm ▸ fgp_smooth ps (q+1).factorization (by decide) (by decide) (eq ▸ small)
  obtain ⟨s, sm, dv⟩ := paid
  have cert := fgp_sieve _ hit rem ⟨s, by simpa [crlLabels] using sm, dv⟩
  change q ∈ fgpPaid ∨ q ∈ fgpOther ∨ (∃ d ∈ fgpDivs, 2 ≤ d ∧ d < q ∧ d ∣ q) at cert
  rcases cert with paid|ok|⟨d, _, two, lt, div⟩
  · exact False.elim (miss (mem_union.mpr (Or.inl (List.mem_toFinset.mpr paid))))
  · exact ok
  exact False.elim (Nat.not_prime_of_dvd_of_lt div two lt pr)

#print axioms fgp_size
#print axioms fgp_smooth
#print axioms fgp_sieve
#print axioms fgp_cover

end FiveSeedForest
