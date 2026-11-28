import UnitaryLiveReduction
import UnitaryFullResult
import UnitaryFiveLeaf
namespace UnitaryGeneral
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound two_pow_of_no_odd_prime)
theorem edge_large {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (large : ∀ p ∈ P, 3 ∣ p+1 → 1000000 ≤ p) (hm43 : 43 ≤ m) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c := by
  intro p hp c hc hd hl hne
  obtain ⟨-, -, F3, F4, -, -, F7, F8⟩ := facts hP w25_hK E
  have hpp := (hP p hp).1
  rcases w25_bw_special hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w25_step_big (T := 1000000) (by norm_num) (large p hp hd) (by norm_num)
  · have h13 : 13 ∈ P := F7 13 (by norm_num) (by norm_num) (by simp) (by norm_num)
    obtain rfl : p = 13 :=
      F3 7 (by norm_num) (by norm_num) (by simp) p hp 13 h13 hd (by norm_num)
    norm_num
  · exact absurd hd (F8 13 (by norm_num) (by norm_num) (by simp) (by norm_num) p hp)
  · rcases w25_next19 hpp hd hl with rfl | h
    · norm_num
    · exact w25_step_big (T := 151) (by norm_num) h (by norm_num)
  · rcases w25_next37 hpp hd hl with rfl | h
    · norm_num
    · exact w25_step_big (T := 739) (by norm_num) h (by norm_num)
  · exact w25_step_big (T := 1459) (by norm_num) (w25_next73 hpp hd hl) (by norm_num)
  · rcases w25_next31 hpp hd hl with rfl | h
    · norm_num
    · exact w25_step_big (T := 619) (by norm_num) h (by norm_num)
  · exact w25_step_big (T := 487) (by norm_num) (w25_next61 hpp hd hl) (by norm_num)
  · exact w25_step_big (T := 2539) (by norm_num) (w25_next127 hpp hd hl) (by norm_num)

/-- The ledger of `5`: the numbers `p + 1`, `p` in a subset of `P`, hold at most two factors
`5` between them. -/
theorem pair_large (hf : H1) {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (large : ∀ p ∈ P, 3 ∣ p+1 → 1000000 ≤ p) (hm43 : 43 ≤ m) : 19 ∈ P ∧ 79 ∈ P := by
  classical
  by_contra hpair
  let β : ℕ → ℚ := (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP w25_hK (by norm_num) E β
    (fun p hp => w25_bw_bounds (hP p hp).1.two_le) (edge_large hP E large hm43)
  have hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ q ∈ L, 0 < β q := fun q hq =>
    lt_of_lt_of_le (by positivity) (w25_bw_bounds (hP q (hLP hq)).1.two_le).1
  let F := L.filter (fun q => 5 ∣ q + 1)
  have hfL : F ⊆ L := Finset.filter_subset _ _
  have hsum := hf F
    (fun q hq => ⟨(hP _ (hLP (hfL hq))).1, (Finset.mem_filter.mp hq).2, hleaf _ (hfL hq)⟩)
    (w25_ledger hP h5 E (hfL.trans hLP))
    (fun c => hpair ⟨hLP (hfL c.1), hLP (hfL c.2)⟩)
  have h5part : ∏ q ∈ F, β q ≤ (800 / 729) * (500 / 498) := by
    apply le_trans _ hsum
    apply Finset.prod_le_prod
    · intro q hq
      exact (hpos _ (hfL hq)).le
    · intro q hq
      split_ifs with he
      · subst q
        norm_num [β]
      · exact (w25_bw_bounds (hP _ (hLP (hfL hq))).1.two_le).2
  have hMpart : ∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro q hq
      exact (hP q (hLP (Finset.mem_filter.mp hq).1)).1
    · intro q hq
      obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hq5 (hleaf q hqL c hc h2 hd ▸ hd))
    · intro q hq
      have hqL := (Finset.mem_filter.mp hq).1
      exact ⟨hpos q hqL, (w25_bw_bounds (hP q (hLP hqL)).1.two_le).2⟩
    · norm_num [β]
  have hM0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), β q :=
    Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le
  have hX : (∏ q ∈ L.filter (fun q => 5 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), β q) ≤
      ((800 / 729) * (500 / 498)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul h5part hMpart hM0 (by norm_num)
  rw [Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q + 1) β] at hX
  have hX0 : (0 : ℚ) ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hpos q hq).le
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 43 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm43)
  have hKK : (((1 + 5 ^ 2 : ℕ) : ℚ) / ((5 ^ 2 : ℕ) : ℚ)) = 26 / 25 := by norm_num
  rw [hKK] at hmain
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ q ∈ L, β q ≤
      (1 + 1 / 2 ^ 43) * (26 / 25) *
        (((800 / 729) * (500 / 498)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    apply mul_le_mul _ hX hX0 (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    linarith
  have h2 : (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) *
      (((800 / 729) * (500 / 498)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) < 2 := by
    norm_num [β]
  linarith




end UnitaryGeneral
