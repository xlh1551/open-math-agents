import Laurel53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p r : ℕ} {S W : Finset ℕ}

/-- The repeated labels and 2 need at most 13 copies each below the cutoff. -/
theorem lrs_repeated (small : r < 14000) (pr : p.Prime)
    (pm : p ∈ insert 2 (crlLabels 53)) :
    (r+1).factorization p ≤ lrsB.factorization p := by
  have low : (r+1).factorization p ≤ 13 := by
    by_contra! high
    have dvd : p^14 ∣ r+1 :=
      (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr high
    have large := (Nat.pow_le_pow_left pr.two_le 14).trans (Nat.le_of_dvd (Nat.succ_pos _) dvd)
    omega
  have div : ∀ s ∈ insert 2 (crlLabels 53), s ∣ lrsA := by decide
  have hit : p^13 ∣ lrsB := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div p pm) 13) _
  exact low.trans ((pr.pow_dvd_iff_le_factorization lrs_nonzero).mp hit)

/-- Every ordinary prime divisor of the shift is a smaller child and occurs
only once. Thus one copy of the entire table product suffices. -/
theorem lrs_shift (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (rm : r ∈ W) (small : r < 14000)
    (prior : ∀ q < r, q ∈ W → q ∈ lrsKeys) : r+1 ∣ lrsB := by
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero r) lrs_nonzero).mp
  intro p
  by_cases pr : p.Prime
  · by_cases hit : p ∣ r+1
    · by_cases special : p ∈ insert 2 S
      · rw [shape] at special
        exact lrs_repeated small pr special
      obtain ⟨ne, out⟩ := not_or.mp (fun h => special (mem_insert.mpr h))
      have pw := chr_child D C rm pr ne out hit
      have odd := (ced_spec D (C.1 pw)).2
      have rem := (ced_spec D (C.1 rm)).2
      have both : 2*p ∣ r+1 :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : p%2 = 1))).mul_dvd_of_dvd_of_dvd
          (by omega) hit
      have size := Nat.le_of_dvd (Nat.succ_pos _) both
      have lt : p < r := by have := pr.two_le; omega
      have listed : p ∣ lrsB := dvd_mul_of_dvd_left (lrs_dvd (prior p lt pw)) _
      have once : (r+1).factorization p ≤ 1 := by
        by_contra! two
        exact clv_once D C rm pw ((pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr two)
      exact once.trans (pr.factorization_pos_of_dvd lrs_nonzero listed)
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

theorem lrs_cover (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (rm : r ∈ W) (small : r < 14000) : r ∈ lrsKeys := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    obtain ⟨pr, mod⟩ := ced_spec D (C.1 rm)
    exact lrs_table pr small mod (lrs_shift D shape C rm small
      (fun q lt qm => ih q lt qm (lt.trans small)))

#print axioms lrs_repeated
#print axioms lrs_shift
#print axioms lrs_cover

end FiveSeedForest
