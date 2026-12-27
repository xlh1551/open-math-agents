import DiphylleiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S V : Finset ℕ}

def dpsDivisors : List ℕ := [149,167,173,179,197,199,211,229,251,269,317]

def dpsCandidates : Finset ℕ :=
  {32911,49927,53503,57037,74623,76471,78607,102607,115327,117127,136951,
    142357,184831,208657,237157,241603,245071,257791}

def dpsFit (g : ℕ → ℕ) : Finset ℕ :=
  dpsCandidates.filter fun p => ∀ s ∈ crlLabels 53, cruMult false p s ≤ g s

/-- Sieve all smooth shifts in this interval before imposing any bounds
on the residual charges. The extra divisors remove eleven composites. -/
theorem dps_cover (el : cisEligible (crlLabels 53) q)
    (lo : 32768 < q+1) (hi : q+1 ≤ 262144) : q ∈ dpsCandidates := by
  let ps := [2,11,17,19,53,79]
  have eq : q+1 = ∏ p ∈ ps.toFinset, p^((q+1).factorization p) := by
    rw [show ps.toFinset = insert 2 (crlLabels 53) by decide]
    refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).trans ?_
    apply prod_subset el.2.2.1
    intro p _ out
    have z : (q+1).factorization p = 0 := by
      by_contra ne
      exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using ne)
    rw [z, pow_zero]
  have hit : q+1 ∈ cspSmooth 262144 1 ps :=
    eq.symm ▸ cyp_smooth ps (q+1).factorization (by decide) (by decide) (eq ▸ hi)
  have extra (p : ℕ) (pm : p ∈ dpsDivisors) : ¬p ∣ q := by
    have lim : ∀ d ∈ dpsDivisors, 1 < d ∧ d < 32768 := by decide
    obtain ⟨gt, lt⟩ := lim p pm
    intro dv
    rcases (Nat.dvd_prime el.1).mp dv with one|same <;> omega
  have cert : ∀ y ∈ cspSmooth 262144 1 [2,11,17,19,53,79],
      32768 < y → (y-1)%6 = 1 → (∃ s ∈ crlLabels 53, s ∣ y) →
      cspSieve (y-1) = true → (∀ d ∈ dpsDivisors, ¬d ∣ y-1) → y-1 ∈ dpsCandidates := by
    decide +kernel
  exact cert _ hit lo el.2.1 el.2.2.2 (csp_sieve el.1) extra

theorem dps_fit (D : Data n S) (shape : S = crlLabels 53)
    (qm : q ∈ cedPaid n S \ (cedPaid n S ∩ ctoFiftyThree.toFinset))
    (hi : q+1 ≤ 262144) :
    let V := cedPaid n S ∩ ctoFiftyThree.toFinset
    let T := sourceForest n S 2
    q ∈ dpsFit (fun s => charge T s - charge V s) := by
  intro V T
  have sub : V ⊆ T := inter_subset_left.trans (dpl_sub n S)
  obtain ⟨paid, miss⟩ := mem_sdiff.mp qm
  have el := cis_left D paid
  rw [shape] at el
  refine mem_filter.mpr ⟨dps_cover el (dpl_far shape D qm) hi, ?_⟩
  intro s sm
  have hs : s ∈ S := by rwa [shape]
  have pr := ((D.repeated s).mp hs).1
  have dv := crc_power false q s
  rw [show cwlKey false q = q by simp [cwlKey]] at dv
  exact ((pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp dv).trans
    (dpl_out sub (dpl_sub n S paid) miss s)

#print axioms dps_cover
#print axioms dps_fit

end FiveSeedForest
