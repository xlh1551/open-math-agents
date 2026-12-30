import Amaranth53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n p q r w : ℕ} {S : Finset ℕ}

/-- Removing the dyadic part and any large child leaves a divisor
whose small odd primes are covered by the fixed catalogue. -/
theorem aml_cover (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ kdnOutside n S false) (dw : w ∣ p+1) (odd : ¬2 ∣ w)
    (small : ∀ q : ℕ, q.Prime → q ∣ w → q < 58000) :
    oxsCover w adoSupport := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  intro q pr dv
  by_cases sm : q ∈ S
  · obtain ⟨listed, rep⟩ := ado_listed.1 q (shape ▸ sm)
    exact ⟨listed, fun _ => rep⟩
  have ne : q ≠ 2 := fun e => odd (e ▸ dv)
  have member := (lvd_child D ha hb pm pr ne sm (dv.trans dw)).1
  have early : q ∈ adoPrefix n S := mem_filter.mpr ⟨member, small q pr dv⟩
  refine ⟨?_, fun sq => (lvd_once D ha hb pm member (sq.trans dw)).elim⟩
  by_cases base : q ∈ trfBase
  · exact ado_listed.2.1 q base
  obtain ⟨C, row, _⟩ :=
    (zzp_catalogue D large cost at60).2 q (mem_sdiff.mpr ⟨early,base⟩)
  exact ado_listed.2.2 _ row

/-- A shift below the square of the catalogue threshold contains at
most one prime at or above that threshold, counting multiplicities.
If present it is itself an ordinary outside prime below the parent. -/
theorem aml_factor (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pm : p ∈ kdnOutside n S false) (cap : p+1 < 58000*58000) :
    1 ≤ branchCost p ∧ ∃ r w : ℕ, p+1 = 2^branchCost p*w*r ∧
      oxsCover w adoSupport ∧
      (r = 1 ∨ (r ∈ kdnOutside n S false ∧ 58000 ≤ r ∧ r < p ∧ 2*r ≤ p+1)) := by
  obtain ⟨po, out⟩ := mem_sdiff.mp (mem_sdiff.mp pm).1
  have res := (crl_plain D po out).2.2
  have one : 1 ≤ branchCost p := by
    apply (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp
    rw [pow_one]
    omega
  refine ⟨one, ?_⟩
  have dvd : 2^branchCost p ∣ p+1 :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr le_rfl
  obtain ⟨b, eq⟩ := dvd
  have db : b ∣ p+1 := by rw [eq]; exact dvd_mul_left _ _
  have odd : ¬2 ∣ b := by
    intro even
    have extra : 2^(branchCost p+1) ∣ p+1 := by
      rw [eq, pow_succ]
      exact mul_dvd_mul_left _ even
    have bad : branchCost p+1 ≤ branchCost p :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp extra
    omega
  by_cases found : ∃ r : ℕ, r.Prime ∧ r ∣ b ∧ 58000 ≤ r
  · obtain ⟨r, pr, dv, big⟩ := found
    have shape := (scl_equality D large cost).1
    have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
    have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
    have away : r ∉ S := by
      rw [shape]
      simp only [crlLabels, mem_insert, mem_singleton]
      omega
    obtain ⟨rm, lt⟩ := lvd_child D ha hb pm pr (by omega) away (dv.trans db)
    obtain ⟨w, split⟩ := dv
    have dw : w ∣ b := by rw [split]; exact dvd_mul_left _ _
    have form : p+1 = 2^branchCost p*w*r := by rw [eq, split, mul_comm r, mul_assoc]
    have small (s : ℕ) (_ : s.Prime) (sd : s ∣ w) : s < 58000 := by
      have prod : r*s ∣ p+1 := dvd_trans (by rw [split]; exact mul_dvd_mul_left r sd) db
      have bound := Nat.le_of_dvd (Nat.succ_pos p) prod
      exact lt_of_not_ge fun high => cap.not_ge ((Nat.mul_le_mul big high).trans bound)
    have wp : 0 < w := Nat.pos_of_ne_zero fun zero => by
      rw [zero, mul_zero, zero_mul] at form
      omega
    have two : 2 ≤ 2^branchCost p*w := by
      apply le_trans _ (Nat.le_mul_of_pos_right _ wp)
      simpa only [pow_one] using Nat.pow_le_pow_right Nat.zero_lt_two one
    exact ⟨r,w,form,aml_cover D large cost at60 pm (dw.trans db)
      (fun even => odd (even.trans dw)) small,Or.inr ⟨rm,big,lt,by rw [form]; exact Nat.mul_le_mul_right r two⟩⟩
  have small (s : ℕ) (pr : s.Prime) (sd : s ∣ b) : s < 58000 :=
    lt_of_not_ge fun high => found ⟨s,pr,sd,high⟩
  exact ⟨1,b,by rw [mul_one,eq],aml_cover D large cost at60 pm db odd small,Or.inl rfl⟩

#print axioms aml_cover
#print axioms aml_factor

end FiveSeedForest
