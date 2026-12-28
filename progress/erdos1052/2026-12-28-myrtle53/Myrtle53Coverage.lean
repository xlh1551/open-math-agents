import Myrtle53Sieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p r : ℕ} {S : Finset ℕ} {b : Bool} {h : ChvVector}
    {M : List (List ℕ)} {A : List ℕ}

theorem myx_masks (b : Bool) : ∀ z ∈ mmxGroups b, ∀ A ∈ z.2,
    7 ∈ A ∧ (b = false → 31 ∈ A) := by
  cases b <;> decide +kernel

theorem myx_avoid (hit : (h,M) ∈ mmxGroups b) (pick : A ∈ M)
    (dis : Disjoint A.toFinset (kdnOutside n S b)) (pm : p ∈ kdnOutside n S b) :
    p ≠ 7 ∧ p ≠ 31 := by
  obtain ⟨seven, high⟩ := myx_masks b (h,M) hit A pick
  have miss : p ∉ A := fun m => disjoint_left.mp dis (List.mem_toFinset.mpr m) pm
  refine ⟨fun e => miss (e.symm ▸ seven), ?_⟩
  cases b
  · exact fun e => miss (e.symm ▸ high rfl)
  intro e
  subst p
  exact (mem_sdiff.mp pm).2 (by decide)

theorem myx_repeated (small : r < 58000) (pr : p.Prime)
    (pm : p ∈ insert 2 (crlLabels 53)) :
    (r+1).factorization p ≤ myxB.factorization p := by
  have low : (r+1).factorization p ≤ 15 := by
    by_contra! high
    have dvd : p^16 ∣ r+1 :=
      (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr high
    have large := (Nat.pow_le_pow_left pr.two_le 16).trans (Nat.le_of_dvd (Nat.succ_pos _) dvd)
    omega
  have div : ∀ s ∈ insert 2 (crlLabels 53), s ∣ lrsA := by decide
  have hit : p^15 ∣ myxB := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div p pm) 15) _
  exact low.trans ((pr.pow_dvd_iff_le_factorization myx_nonzero).mp hit)

/-- Each ordinary prime in the shift occurs only once and is a smaller
outside prime. Only 2 and the five support labels can need extra copies. -/
theorem myx_shift (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (rm : r ∈ kdnOutside n S b) (small : r < 58000)
    (prior : ∀ q < r, q ∈ kdnOutside n S b → q ∈ myxKeys) : r+1 ∣ myxB := by
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero r) myx_nonzero).mp
  intro p
  by_cases pr : p.Prime
  · by_cases hit : p ∣ r+1
    · by_cases special : p ∈ insert 2 S
      · rw [shape] at special
        exact myx_repeated small pr special
      obtain ⟨ne, out⟩ := not_or.mp (fun h => special (mem_insert.mpr h))
      obtain ⟨pm, lt⟩ := lvd_child D ha hb rm pr ne out hit
      have listed : p ∣ myxB := dvd_mul_of_dvd_left (myx_dvd (prior p lt pm)) _
      have once : (r+1).factorization p ≤ 1 := by
        by_contra! two
        exact lvd_once D ha hb rm pm ((pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr two)
      exact once.trans (pr.factorization_pos_of_dvd myx_nonzero listed)
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

theorem myx_cover (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (hit : (h,M) ∈ mmxGroups b) (pick : A ∈ M)
    (dis : Disjoint A.toFinset (kdnOutside n S b))
    (pm : p ∈ kdnOutside n S b) (small : p < 58000) : p ∈ myxKeys := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨pr, mod⟩ := ced_spec D (lvd_sub D b pm)
    obtain ⟨seven, thirty⟩ := myx_avoid hit pick dis pm
    exact myx_table pr small mod seven thirty (myx_shift D shape ha hb pm small
      (fun q lt qm => ih q lt qm (lt.trans small)))

#print axioms myx_masks
#print axioms myx_avoid
#print axioms myx_repeated
#print axioms myx_shift
#print axioms myx_cover

end FiveSeedForest
