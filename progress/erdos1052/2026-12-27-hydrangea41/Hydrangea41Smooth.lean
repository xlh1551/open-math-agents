import Hellebore41Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- The discounted paid keys in nondecreasing order of outside price. -/
def hyrPaid : List ℕ := [
  37,43,67,157,163,151,271,241,373,577,607,631,
  967,1087,1291,2311,3001,3607,3361,2887,4597,3343,5167,5323,
  17137,10111,11551,12007,13903,14431,21487,22303,41983,49927,53791]

def hyrOther : List ℕ := [
  19843,24547,32911,53503,57037,57727,71257,76471,78607,105943,109141,117127,
  168673,184831,189583,208657,237157,241603,255511,260677,279751,285031,317503,392767,
  408271,432343,503233,561373,582691,650011,671743,702847,730591,739327,867577,947263,
  995587]

def hyrDivs : List ℕ := [
  5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
  89,103,113,127,149,151,167,179,191,199,211,223,229,257,269,317,409,449,461,499,
  541,569,617]

def hyrFree : Finset ℕ := {7,31,127,8191}
def hyrKeys : Finset ℕ := hyrPaid.toFinset ∪ hyrFree

theorem hyr_size : hyrPaid.length = 35 ∧ hyrPaid.Nodup ∧
    Disjoint hyrPaid.toFinset hyrFree ∧ hyrKeys.card = 39 := by decide +kernel

theorem hyr_smooth (ps : List ℕ) (f : ℕ → ℕ) (nd : ps.Nodup)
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

/-- Among 654 smooth shifts, 257 meet the residue and paid-label tests.
The 185 unlisted candidates have explicit proper divisors. -/
theorem hyr_sieve : ∀ y ∈ cspSmooth 1000000 1 [2,11,17,19,41,79],
    (y-1)%6 = 1 → (∃ s ∈ [11,17,19,41,79], s ∣ y) →
    y-1 ∈ hyrPaid ∨ y-1 ∈ hyrOther ∨
    (∃ d ∈ hyrDivs, 2 ≤ d ∧ d < y-1 ∧ d ∣ y-1) := by
  decide +kernel

theorem hyr_cover {q : ℕ} (pr : q.Prime) (rem : q%6 = 1)
    (supp : (q+1).primeFactors ⊆ insert 2 (crlLabels 41))
    (paid : ∃ s ∈ crlLabels 41, s ∣ q+1) (small : q+1 ≤ 1000000)
    (miss : q ∉ hyrKeys) : q ∈ hyrOther := by
  let ps : List ℕ := [2,11,17,19,41,79]
  have eq : q+1 = ∏ p ∈ ps.toFinset, p^((q+1).factorization p) := by
    rw [show ps.toFinset = insert 2 (crlLabels 41) by decide]
    refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).trans ?_
    apply prod_subset supp
    intro p _ out
    have z : (q+1).factorization p = 0 := by
      by_contra ne
      exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using ne)
    rw [z, pow_zero]
  have hit : q+1 ∈ cspSmooth 1000000 1 ps := by
    exact eq.symm ▸ hyr_smooth ps (q+1).factorization (by decide) (by decide) (eq ▸ small)
  obtain ⟨s, sm, dv⟩ := paid
  have cert := hyr_sieve _ hit rem ⟨s, by simpa [crlLabels] using sm, dv⟩
  change q ∈ hyrPaid ∨ q ∈ hyrOther ∨ (∃ d ∈ hyrDivs, 2 ≤ d ∧ d < q ∧ d ∣ q) at cert
  rcases cert with paid|ok|⟨d, _, two, lt, div⟩
  · exact False.elim (miss (mem_union.mpr (Or.inl (List.mem_toFinset.mpr paid))))
  · exact ok
  exact False.elim (Nat.not_prime_of_dvd_of_lt div two lt pr)

#print axioms hyr_size
#print axioms hyr_smooth
#print axioms hyr_sieve
#print axioms hyr_cover

end FiveSeedForest
