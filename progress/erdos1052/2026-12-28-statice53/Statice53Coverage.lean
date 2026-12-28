import Statice53Sieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {n p r c : ℕ} {S : Finset ℕ} {b : Bool} {C : List ℕ}

theorem stx_repeated (small : r < 22000) (pr : p.Prime)
    (pm : p ∈ insert 2 (crlLabels 53)) :
    (r+1).factorization p ≤ stxB.factorization p := by
  have low : (r+1).factorization p ≤ 15 := by
    by_contra! high
    have dvd : p^16 ∣ r+1 :=
      (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr high
    have large := (Nat.pow_le_pow_left pr.two_le 16).trans (Nat.le_of_dvd (Nat.succ_pos _) dvd)
    omega
  have div : ∀ s ∈ insert 2 (crlLabels 53), s ∣ lrsA := by decide
  have hit : p^15 ∣ stxB := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div p pm) 15) _
  exact low.trans ((pr.pow_dvd_iff_le_factorization stx_nonzero).mp hit)

/-- Each ordinary prime in the shift occurs only once and is a smaller
outside prime. Only 2 and the five support labels can need extra copies. -/
theorem stx_shift (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (rm : r ∈ kdnOutside n S b) (small : r < 22000)
    (prior : ∀ q < r, q ∈ kdnOutside n S b → q ∈ stxKeys) : r+1 ∣ stxB := by
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero r) stx_nonzero).mp
  intro p
  by_cases pr : p.Prime
  · by_cases hit : p ∣ r+1
    · by_cases special : p ∈ insert 2 S
      · rw [shape] at special
        exact stx_repeated small pr special
      obtain ⟨ne, out⟩ := not_or.mp (fun h => special (mem_insert.mpr h))
      obtain ⟨pm, lt⟩ := lvd_child D ha hb rm pr ne out hit
      have listed : p ∣ stxB := dvd_mul_of_dvd_left (stx_dvd (prior p lt pm)) _
      have once : (r+1).factorization p ≤ 1 := by
        by_contra! two
        exact lvd_once D ha hb rm pm ((pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr two)
      exact once.trans (pr.factorization_pos_of_dvd stx_nonzero listed)
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

theorem stx_key (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (pm : p ∈ kdnOutside n S b) (small : p < 22000) : p ∈ stxKeys := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨pr, mod⟩ := ced_spec D (lvd_sub D b pm)
    exact stx_table pr small mod (stx_shift D shape ha hb pm small
      (fun q lt qm => ih q lt qm (lt.trans small)))

theorem stx_sound : ∀ x ∈ stxUniverse, 2^x.2.1 ∣ x.1+1 ∧ ¬2^(x.2.1+1) ∣ x.1+1 ∧
    ∀ q ∈ x.2.2, q.Prime ∧ q ≠ 2 ∧ q ∉ crlLabels 53 ∧ q ∣ x.1+1 := by
  have cert : ∀ x ∈ stxUniverse, 2^x.2.1 ∣ x.1+1 ∧ ¬2^(x.2.1+1) ∣ x.1+1 ∧
      ∀ q ∈ x.2.2, 2 ≤ q ∧ q < 160*160 ∧ (∀ m ∈ List.range 160, 2 ≤ m → m*m ≤ q → ¬m ∣ q) ∧
        q ≠ 2 ∧ q ∉ crlLabels 53 ∧ q ∣ x.1+1 := by
    decide +kernel
  intro x xm
  obtain ⟨hit, miss, kids⟩ := cert x xm
  refine ⟨hit, miss, ?_⟩
  intro q qm
  obtain ⟨lo, hi, test, rest⟩ := kids q qm
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩, rest⟩
  intro m two le
  exact test m (List.mem_range.mpr (lt_of_le_of_lt le (Nat.sqrt_lt.mpr hi))) two (Nat.le_sqrt.mp le)

theorem stx_item (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (pm : p ∈ kdnOutside n S b) (row : (p,c,C) ∈ stxUniverse) :
    branchCost p = c ∧ ∀ q ∈ C, q ∈ kdnOutside n S b ∧ q < p ∧ q ∣ p+1 := by
  obtain ⟨div, miss, test⟩ := stx_sound _ row
  constructor
  · unfold branchCost
    have pos := Nat.succ_ne_zero p
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge
      (fun h => miss ((padicValNat_dvd_iff_le pos).mpr h)))) ((padicValNat_dvd_iff_le pos).mp div)
  intro q qm
  obtain ⟨pr, ne, out, dv⟩ := test q qm
  obtain ⟨m, lt⟩ := lvd_child D ha hb pm pr ne (by rwa [shape]) dv
  exact ⟨m, lt, dv⟩

theorem stx_full (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    myxCover (nrxPrefix (kdnOutside n S b) 22000) stxUniverse := by
  intro p pm
  obtain ⟨member, small⟩ := mem_filter.mp pm
  have mem := stx_key D shape ha hb member small
  obtain ⟨⟨s,c,L⟩, row, eq⟩ := List.mem_map.mp mem
  change s = p at eq
  subst s
  obtain ⟨cost, all⟩ := stx_item D shape ha hb member row
  refine ⟨L, by rwa [cost], ?_⟩
  intro q qm
  obtain ⟨m, lt, dv⟩ := all q qm
  exact ⟨mem_filter.mpr ⟨m, lt.trans small⟩, lt, dv⟩

#print axioms stx_repeated
#print axioms stx_shift
#print axioms stx_key
#print axioms stx_sound
#print axioms stx_item
#print axioms stx_full

end FiveSeedForest
