import Hibiscus41Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p r : ℕ} {S W L : Finset ℕ}

/-- The repeated labels and 2 need at most 15 copies each below the cutoff. -/
theorem hbs_repeated (small : r < 36000) (pr : p.Prime)
    (pm : p ∈ insert 2 (crlLabels 41)) :
    (r+1).factorization p ≤ hbsB.factorization p := by
  have low : (r+1).factorization p ≤ 15 := by
    by_contra! high
    have dvd : p^16 ∣ r+1 :=
      (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr high
    have large := (Nat.pow_le_pow_left pr.two_le 16).trans (Nat.le_of_dvd (Nat.succ_pos _) dvd)
    omega
  have div : ∀ s ∈ insert 2 (crlLabels 41), s ∣ hbsA := by decide
  have hit : p^15 ∣ hbsB := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div p pm) 15) _
  exact low.trans ((pr.pow_dvd_iff_le_factorization hbs_nonzero).mp hit)

/-- Every ordinary prime divisor of the shift is a smaller child and occurs
only once. Thus one copy of the entire table product suffices. -/
theorem hbs_shift (D : Data n S) (shape : S = crlLabels 41) (C : chrClosed n S W)
    (rm : r ∈ W) (small : r < 36000)
    (prior : ∀ q < r, q ∈ W → q ∈ hbsKeys) : r+1 ∣ hbsB := by
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero r) hbs_nonzero).mp
  intro p
  by_cases pr : p.Prime
  · by_cases hit : p ∣ r+1
    · by_cases special : p ∈ insert 2 S
      · rw [shape] at special
        exact hbs_repeated small pr special
      obtain ⟨ne, out⟩ := not_or.mp (fun h => special (mem_insert.mpr h))
      have pw := chr_child D C rm pr ne out hit
      have odd := (ced_spec D (C.1 pw)).2
      have rem := (ced_spec D (C.1 rm)).2
      have both : 2*p ∣ r+1 :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : p%2 = 1))).mul_dvd_of_dvd_of_dvd
          (by omega) hit
      have size := Nat.le_of_dvd (Nat.succ_pos _) both
      have lt : p < r := by have := pr.two_le; omega
      have listed : p ∣ hbsB := dvd_mul_of_dvd_left (hbs_dvd (prior p lt pw)) _
      have once : (r+1).factorization p ≤ 1 := by
        by_contra! two
        exact evg_simple D C rm pw ((pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr two)
      exact once.trans (pr.factorization_pos_of_dvd hbs_nonzero listed)
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

theorem hbs_cover (D : Data n S) (shape : S = crlLabels 41) (C : chrClosed n S W)
    (rm : r ∈ W) (small : r < 36000) : r ∈ hbsKeys := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    obtain ⟨pr, mod⟩ := ced_spec D (C.1 rm)
    exact hbs_table pr small mod (hbs_shift D shape C rm small
      (fun q lt qm => ih q lt qm (lt.trans small)))

theorem hbs_coverage (D : Data n S) (shape : S = crlLabels 41)
    (sel : hthChosen n S 10 20 L) :
    ∀ r ∈ csmW n S false L, r < 36000 → r ∈ hbsKeys :=
  fun _ rm small => hbs_cover D shape (hth_closed D sel) rm small

#print axioms hbs_repeated
#print axioms hbs_shift
#print axioms hbs_cover
#print axioms hbs_coverage

end FiveSeedForest
