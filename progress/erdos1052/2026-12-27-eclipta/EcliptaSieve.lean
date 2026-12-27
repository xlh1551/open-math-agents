import EcliptaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def eclBase : List ℕ := [2,11,17,19,53,79] ++ eclUniverse.map Prod.fst

def eclDivs : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
  67,71,73,79,83,89,97,101,103,107,109,113,127,137,139,151,157,167,181,227]

def eclTwice : List ℕ := [37,43,67,73,157]

theorem ecl_powers {p i y f H : ℕ} (pp : 2 ≤ p) (h : p^i*y ≤ H) (lim : i < f) :
    p^i*y ∈ cspPowers p H f y := by
  induction f generalizing i y with
  | zero => omega
  | succ f ih =>
    have lo := (Nat.le_mul_of_pos_left y (pow_pos (lt_of_lt_of_le Nat.zero_lt_two pp) i)).trans h
    rw [cspPowers, if_pos lo]
    cases i with
    | zero => simp
    | succ i =>
      rw [pow_succ, mul_assoc] at h ⊢
      exact List.mem_cons.mpr (Or.inr (ih h (by omega)))

theorem ecl_limit_pow {p i y H : ℕ} (pp : 2 ≤ p) (yp : 0 < y) (h : p^i*y ≤ H) (cap : H ≤ 2^50) :
    i < 51 := by
  have le : 2^i ≤ (2:ℕ)^50 :=
    (Nat.pow_le_pow_left pp i).trans
      ((Nat.le_mul_of_pos_right _ yp).trans (h.trans cap))
  have := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp le
  omega

theorem ecl_base : eclBase.Nodup ∧ ∀ p ∈ eclBase, 2 ≤ p := by
  decide +kernel

theorem ecl_sieve : ∀ y ∈ cspSmooth 58000 1 eclBase, 2 < y → (y-1)%6 = 1 →
    y-1 ∉ ({7,13,103,127,31,61} : Finset ℕ) →
    (∃ d ∈ eclDivs, 2 ≤ d ∧ d < y-1 ∧ d ∣ y-1) ∨
    (∃ d ∈ eclTwice, d^2 ∣ y) ∨ y-1 ∈ eclUniverse.map Prod.fst := by
  decide +kernel

theorem ecl_smooth (ps : List ℕ) (f : ℕ → ℕ) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, 2 ≤ p) (hi : (∏ p ∈ ps.toFinset, p^f p) ≤ 58000) :
    (∏ p ∈ ps.toFinset, p^f p) ∈ cspSmooth 58000 1 ps := by
  induction ps with
  | nil => simp [cspSmooth]
  | cons p ps ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ ps.toFinset := by simpa using fresh
    rw [List.toFinset_cons, prod_insert miss] at hi ⊢
    have pp := pr p (by simp)
    have facts (s : ℕ) (h : s ∈ ps) := pr s (List.mem_cons_of_mem _ h)
    have pos : 0 < ∏ s ∈ ps.toFinset, s^f s :=
      prod_pos fun s sm => pow_pos (Nat.zero_lt_two.trans_le (facts s (List.mem_toFinset.mp sm))) _
    have lb := Nat.le_mul_of_pos_left (∏ s ∈ ps.toFinset, s^f s) (pow_pos (Nat.zero_lt_two.trans_le pp) (f p))
    rw [cspSmooth]
    exact List.mem_flatMap.mpr ⟨_, ih rest facts (lb.trans hi),
      ecl_powers pp hi (ecl_limit_pow pp pos hi (by decide))⟩

variable {b : Bool} {X V : Finset ℕ}

/-- Strong induction exposes all prime divisors of p+1 in the smooth
enumeration. Five square divisors suffice to remove the exceptional shifts. -/
theorem ecl_universe (good : eclGood b V X) (p : ℕ) (pm : p ∈ X) :
    p ∈ eclUniverse.map Prod.fst := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨pr, res, small, _, miss, _, _, child⟩ := good p pm
    have pure : (p+1).primeFactors ⊆ eclBase.toFinset := by
      intro q qm
      apply List.mem_toFinset.mpr
      apply List.mem_append.mpr
      by_cases fixed : q = 2 ∨ q ∈ crlLabels 53
      · exact Or.inl (by simpa only [crlLabels, mem_insert, mem_singleton, List.mem_cons,
          List.not_mem_nil, or_false] using fixed)
      obtain ⟨ne, out⟩ := not_or.mp fixed
      have hit := child q (Nat.prime_of_mem_primeFactors qm) ne out (Nat.dvd_of_mem_primeFactors qm)
      exact Or.inr (ih q hit.2.1 hit.1)
    have eq : p+1 = ∏ q ∈ eclBase.toFinset, q^((p+1).factorization q) := by
      refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans ?_
      apply prod_subset pure
      intro q _ out
      have z : (p+1).factorization q = 0 := by
        by_contra ne
        exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using ne)
      rw [z, pow_zero]
    have hi : p+1 ≤ 58000 := small
    have hit : p+1 ∈ cspSmooth 58000 1 eclBase := by
      exact eq.symm ▸ ecl_smooth eclBase (p+1).factorization ecl_base.1 ecl_base.2 (eq ▸ hi)
    have big := pr.one_lt
    rcases ecl_sieve (p+1) hit (by omega) res miss with bad|twice|m
    · obtain ⟨d, _, two, lt, dv⟩ := bad
      exact (Nat.not_prime_of_dvd_of_lt dv two lt pr).elim
    · obtain ⟨d, dm, dv⟩ := twice
      have cert : ∀ q ∈ eclTwice, q.Prime ∧ q ≠ 2 ∧ q ∉ crlLabels 53 := by decide
      obtain ⟨dp, ne, out⟩ := cert d dm
      exact ((child d dp ne out ((dvd_pow_self d (by decide : 2 ≠ 0)).trans dv)).2.2 dv).elim
    exact m

#print axioms ecl_powers
#print axioms ecl_limit_pow
#print axioms ecl_base
#print axioms ecl_sieve
#print axioms ecl_smooth
#print axioms ecl_universe

end FiveSeedForest
