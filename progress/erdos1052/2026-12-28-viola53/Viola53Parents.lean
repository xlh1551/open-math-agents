import Viola53Band

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q h r : ℕ} {S W : Finset ℕ}

theorem vla_small (sub : vlaA ⊆ W) (low : vlaT vlaA 23 ≤ arnRatio W)
    (qm : q ∈ W) : q = 43 ∨ 1700 < q := by
  by_cases key : q ∈ vlaA
  · simp only [vlaA, mem_insert, mem_singleton] at key
    omega
  right
  by_contra! small
  have qq : (q:ℚ) ≤ 1700 := by exact_mod_cast small
  have upper : arnRatio (W \ vlaA) ≤ (1700:ℚ)/1701 := by
    apply (arn_single (mem_sdiff.mpr ⟨qm,key⟩)).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [qq]
  apply vla_gaps.2.2.1.not_ge
  apply low.trans
  rw [←tus_ratio sub]
  exact mul_le_mul_of_nonneg_right upper (by decide +kernel)

/-- The exceptional parent would require a spare 79. -/
theorem vla_exception (one : ulmOne (lotChosen n S) W 17)
    (mask : W ∩ lotChosen n S = vlaA) : 6793 ∉ W := by
  intro pm
  have miss : 6793 ∉ lotChosen n S := by
    intro chosen
    have hit := mem_inter.mpr ⟨pm,chosen⟩
    rw [mask] at hit
    exact (by decide : 6793 ∉ vlaA) hit
  have member := mem_sdiff.mpr ⟨pm,miss⟩
  have dvd : 79 ∣ shiftProduct (W \ lotChosen n S) :=
    dvd_trans (by decide : 79 ∣ 6793+1) (dvd_prod_of_mem (fun p : ℕ => p+1) member)
  have pos : 0 < shiftProduct (W \ lotChosen n S) := prod_pos fun _ _ => Nat.succ_pos _
  have paid : 0 < ulmRest (lotChosen n S) W 79 :=
    (by decide : Nat.Prime 79).factorization_pos_of_dvd pos.ne' dvd
  rw [one 79 (by decide), if_neg (by decide : 79 ≠ 17)] at paid
  exact (lt_irrefl _) paid

theorem vla_row (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (size : ∀ p ∈ W, p = 43 ∨ 1700 < p) (miss : 6793 ∉ W)
    (row : (q,h) ∈ vlaRows) (qm : q ∈ W) (rm : r ∈ W) (div : q ∣ r+1)
    (cut : llbY r * llbBoost q < vlaG) : r = h := by
  obtain ⟨base, _, wide, pair⟩ := vla_sizes _ row
  change 43 ≤ q at base
  have price := zero_le_one.trans (llb_boost (ced_spec D (C.1 qm)).1.one_lt)
  have child : q ∈ ordinaryChildren W r := mem_filter.mpr ⟨qm, div⟩
  by_cases single : ∀ p ∈ ordinaryChildren W r, p = q
  · obtain ⟨k, eq, rem, supp⟩ := evg_single D C rm child single
    by_cases big : 2000 ≤ k
    · apply (cut.not_ge (wide.trans _)).elim
      exact mul_le_mul_of_nonneg_right (llb_floor (by positivity : 0 < q*2000)
        ((Nat.mul_le_mul_left q big).trans_eq eq.symm)) price
    rw [shape] at supp
    have check := vla_single (q,h) row k (eyb_smooth rem (by omega) supp)
    have same : q*k-1 = r := by omega
    simp only [same] at check
    rcases check with bad | hit | except | ⟨d, _, two, lt, dvd⟩
    · exact (cut.not_ge bad).elim
    · exact hit
    · exact (miss (except ▸ rm)).elim
    exact (Nat.not_prime_of_dvd_of_lt dvd two lt (ced_spec D (C.1 rm)).1).elim
  push Not at single
  obtain ⟨p, pm, ne⟩ := single
  have ranges : (43 ≤ p ∧ 1700 < q) ∨ (43 ≤ q ∧ 1700 < p) := by
    have sp := size p (mem_filter.mp pm).1
    have sq := size q qm
    omega
  have lower : 146200 ≤ 2*q*p := by
    rcases ranges with ⟨p0,q0⟩ | ⟨q0,p0⟩
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show 1700 ≤ q by omega)) p0
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 q0) (show 1700 ≤ p by omega)
  have room : 146200 ≤ r+1 := by
    rcases evg_double D C rm child pm ne.symm with eq | le
    · exact lower.trans_eq eq.symm
    exact lower.trans ((Nat.mul_le_mul_right p (Nat.mul_le_mul_right q (by decide : 2 ≤ 4))).trans le)
  exact (cut.not_ge (pair.trans
    (mul_le_mul_of_nonneg_right (llb_floor (by decide : 0 < 146200) room) price))).elim

theorem vla_force (D : Data n S) (shape : S = crlLabels 53)
    (sub : W ⊆ anchorForest n S) (C : chrClosed n S W)
    (one : ulmOne (lotChosen n S) W 17) (mask : W ∩ lotChosen n S = vlaA)
    (low : vlaT vlaA 23 ≤ arnRatio W) (hi : arnRatio W ≤ vlaBeta * vlaT vlaA 23) : False := by
  have keys : vlaA ⊆ W := mask ▸ (show W ∩ lotChosen n S ⊆ W from inter_subset_left)
  have tight : llpRate 17 * arnRatio W < vlaG * (lotTail * urtP (W ∩ lotChosen n S)) := by
    rw [mask]
    exact (mul_le_mul_of_nonneg_left hi (zero_le_one.trans (llp_rate 17))).trans_lt vla_gaps.2.1
  have force (p a : ℕ) (row : (p,a) ∈ vlaRows) (pm : p ∈ W) : a ∈ W := by
    obtain ⟨s, sm, dv, cut⟩ := vla_parent D shape C sub one (by decide) pm vla_gaps.1 (vla_sizes _ row).2.1 tight
    have eq := vla_row D shape C (fun _ => vla_small keys low) (vla_exception one mask)
      row pm sm dv cut
    exact eq ▸ sm
  have m1 := force 43 5503 (by decide) (keys (by decide))
  have m2 := force 2311 4621 (by decide) (keys (by decide))
  have m3 := force 4621 9241 (by decide) m2
  have m4 := force 9241 18481 (by decide) m3
  have all : vlaForced ⊆ W := by
    intro p pm
    have check : vlaForced ⊆ insert 5503 (insert 4621 (insert 9241 (insert 18481 vlaA))) := by decide
    exact (insert_subset m1 (insert_subset m2 (insert_subset m3 (insert_subset m4 keys)))) (check pm)
  apply vla_gaps.2.2.2.1.not_ge
  apply low.trans
  rw [←tus_ratio all]
  exact mul_le_of_le_one_left (by decide +kernel) (arn_upper _)

#print axioms vla_small
#print axioms vla_exception
#print axioms vla_row
#print axioms vla_force

end FiveSeedForest
