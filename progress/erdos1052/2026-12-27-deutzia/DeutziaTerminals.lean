import DeutziaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q t : ℕ} {S V : Finset ℕ}

def deuList (t : ℕ) : Finset ℕ :=
  if t = 41 then {37,157,241,373,577,3001,3361,4597,17137,57037}
  else {37,157,241,373,577,1801,3001,4597,22153,57037}

theorem deu_card (t : ℕ) : (deuList t).card = 10 := by
  unfold deuList
  split <;> decide

/-- Sieve the smooth shifts only for terminals requiring exactly one
dyadic place. The other terminals cost at least two each. -/
theorem deu_smooth (ht : t = 41 ∨ t = 53) (pr : q.Prime) (res : q%6 = 1)
    (sub : (q+1).primeFactors ⊆ insert 2 (crlLabels t))
    (small : q < 58000) (one : branchCost q = 1) : q ∈ deuList t := by
  let ps := [2,11,17,19,t,79]
  have nd : ps.Nodup := by unfold ps; rcases ht with rfl|rfl <;> decide
  have prime : ∀ p ∈ ps, Nat.Prime p := by unfold ps; rcases ht with rfl|rfl <;> decide
  have eq : q+1 = ∏ p ∈ ps.toFinset, p^((q+1).factorization p) := by
    rw [show ps.toFinset = insert 2 (crlLabels t) by unfold ps; rcases ht with rfl|rfl <;> decide]
    refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).trans ?_
    apply prod_subset sub
    intro p _ out
    have z : (q+1).factorization p = 0 := by
      by_contra ne
      exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using ne)
    rw [z, pow_zero]
  have hit : q+1 ∈ cspSmooth 262144 1 ps := by
    have hi : q+1 ≤ 262144 := by omega
    exact eq.symm ▸ cyp_smooth ps (q+1).factorization nd prime (eq ▸ hi)
  have miss : ¬4 ∣ q+1 := by
    intro dvd
    have two : 2 ≤ branchCost q := (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp dvd
    omega
  have cert : ∀ y ∈ cspSmooth 262144 1 ps, 2 < y → y ≤ 58000 → (y-1)%6 = 1 →
      ¬4 ∣ y → cspSieve (y-1) = true → y-1 ∈ deuList t := by
    unfold ps
    rcases ht with rfl|rfl <;> decide +kernel
  exact cert _ hit (Nat.succ_lt_succ pr.one_lt) small res miss (csp_sieve pr)

theorem deu_closed (D : Data n S)
    (mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000) :
    chrClosed n S V := by
  constructor
  · intro q qm
    obtain ⟨po, out, _⟩ := (mem q).mp qm
    have res := (crl_plain D po out).2.2
    exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨(mem_sdiff.mp po).1, by omega, out⟩⟩
  intro q qm p pm dv
  obtain ⟨po, out, lo⟩ := (mem q).mp qm
  obtain ⟨pn, ne, away⟩ := mem_filter.mp (mem_of_mem_erase pm)
  have pr := Nat.prime_of_mem_primeFactors pn
  have hit : p ∣ crdPower n q+1 := by rwa [(crl_plain D po out).1]
  have ord := ctn_force D pr ne po hit
  have res := (crl_plain D ord away).2.2
  exact (mem p).mpr ⟨ord, away, by have := Nat.le_of_dvd (Nat.succ_pos q) dv; omega⟩

theorem deu_budget (D : Data n S)
    (mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    (∑ q ∈ V, branchCost q) ≤ 57 := by
  have sub : V ⊆ crdOutside n S := fun q qm => ((mem q).mp qm).1
  have pay : 2^(∑ q ∈ V, branchCost q) ∣ ∏ q ∈ V, (crdPower n q+1) := by
    rw [←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro q qm
    obtain ⟨po, out, _⟩ := (mem q).mp qm
    rw [(crl_plain D po out).1]
    exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mpr le_rfl
  have away : S ⊆ crdOutside n S \ V := fun s sm => mem_sdiff.mpr
    ⟨crd_cover D sm, fun h => ((mem s).mp h).2.1 sm⟩
  have five : S.card = 5 := by rcases D.shape with e|e <;> rw [e] <;> decide
  have count := card_le_card away
  have total := (crl_budget D sub pay).trans cap
  omega

theorem deu_terminals (D : Data n S)
    (mem : ∀ q, q ∈ V ↔ q ∈ crdOutside n S ∧ q ∉ S ∧ q < 58000)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    (arn_terminals V).card ≤ 33 := by
  let R := arn_terminals V
  have sub : R ⊆ V := filter_subset _ _
  obtain ⟨t, ht, shape⟩ : ∃ t : ℕ, (t = 41 ∨ t = 53) ∧ S = crlLabels t := by
    rcases D.shape with h|h
    · exact ⟨41, Or.inl rfl, h⟩
    exact ⟨53, Or.inr rfl, h⟩
  have list : R.filter (fun q => branchCost q = 1) ⊆ deuList t := by
    intro q qm
    obtain ⟨rm, one⟩ := mem_filter.mp qm
    obtain ⟨po, out, lo⟩ := (mem q).mp (sub rm)
    obtain ⟨_, pr, res⟩ := crl_plain D po out
    have support := chr_support D (deu_closed D mem) rm
    rw [shape] at support
    exact deu_smooth ht pr res support lo one
  have count := (card_le_card list).trans (deu_card t).le
  have cost : (∑ q ∈ R, branchCost q) ≤ 57 :=
    (sum_le_sum_of_subset sub).trans (deu_budget D mem cap)
  have two : (∑ _q ∈ R, (2:ℕ)) ≤
      ∑ q ∈ R, (branchCost q + if branchCost q = 1 then 1 else 0) := by
    apply sum_le_sum
    intro q qm
    obtain ⟨po, out, _⟩ := (mem q).mp (sub qm)
    have lo := cyn_cost (crl_plain D po out).2.2
    split <;> omega
  rw [sum_add_distrib, ←sum_filter] at two
  simp only [sum_const, smul_eq_mul, mul_one] at two
  change R.card ≤ 33
  omega

#print axioms deu_card
#print axioms deu_smooth
#print axioms deu_closed
#print axioms deu_budget
#print axioms deu_terminals

end FiveSeedForest
