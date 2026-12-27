import FlaxRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p r : ℕ} {S W L : Finset ℕ}

/-- The repeated labels and 2 need at most 17 copies each below the cutoff. -/
theorem flx_repeated (small : r < 160000) (pr : p.Prime)
    (pm : p ∈ insert 2 (crlLabels 53)) :
    (r+1).factorization p ≤ flxB.factorization p := by
  have low : (r+1).factorization p ≤ 17 := by
    by_contra! high
    have dvd : p^18 ∣ r+1 :=
      (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr high
    have large := (Nat.pow_le_pow_left pr.two_le 18).trans (Nat.le_of_dvd (Nat.succ_pos _) dvd)
    omega
  have div : ∀ s ∈ insert 2 (crlLabels 53), s ∣ flxA := by decide
  have hit : p^17 ∣ flxB := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div p pm) 17) _
  exact low.trans ((pr.pow_dvd_iff_le_factorization flx_nonzero).mp hit)

/-- Every ordinary prime divisor of the shift is a smaller child and occurs
only once. Thus one copy of the entire table product suffices. -/
theorem flx_shift (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (rm : r ∈ W) (small : r < 160000)
    (prior : ∀ q < r, q ∈ W → q ∈ flxKeys) : r+1 ∣ flxB := by
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero r) flx_nonzero).mp
  intro p
  by_cases pr : p.Prime
  · by_cases hit : p ∣ r+1
    · by_cases special : p ∈ insert 2 S
      · rw [shape] at special
        exact flx_repeated small pr special
      obtain ⟨ne, out⟩ := not_or.mp (fun h => special (mem_insert.mpr h))
      have pw := chr_child D C rm pr ne out hit
      have odd := (ced_spec D (C.1 pw)).2
      have rem := (ced_spec D (C.1 rm)).2
      have both : 2*p ∣ r+1 :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : p%2 = 1))).mul_dvd_of_dvd_of_dvd
          (by omega) hit
      have size := Nat.le_of_dvd (Nat.succ_pos _) both
      have lt : p < r := by have := pr.two_le; omega
      have listed : p ∣ flxB := dvd_mul_of_dvd_left (flx_dvd (prior p lt pw)) _
      have once : (r+1).factorization p ≤ 1 := by
        by_contra! two
        exact evg_simple D C rm pw ((pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr two)
      exact once.trans (pr.factorization_pos_of_dvd flx_nonzero listed)
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

theorem flx_cover (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (drop : 31 ∉ W) (rm : r ∈ W) (small : r < 160000) : r ∈ flxKeys := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    obtain ⟨pr, mod⟩ := ced_spec D (C.1 rm)
    have ne : r ≠ 31 := fun e => drop (e ▸ rm)
    exact flx_table pr small mod ne (flx_shift D shape C rm small
      (fun q lt qm => ih q lt qm (lt.trans small)))

theorem flx_complete (D : Data n S) (shape : S = crlLabels 53)
    (miss : ¬4 ∣ n.factorization 11) (sel : eutChosen n S L) :
    ∀ r ∈ csmW n S true L, r < 160000 → r ∈ flxKeys := by
  have drop : 31 ∉ csmW n S true L :=
    fun h => (csm_mem h).2.2.2 (by decide : 31 ∈ clvDrop true)
  exact fun _ rm small => flx_cover D shape (eut_closed D miss sel) drop rm small

#print axioms flx_repeated
#print axioms flx_shift
#print axioms flx_cover
#print axioms flx_complete

end FiveSeedForest
