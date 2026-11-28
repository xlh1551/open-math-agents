import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3
-- Credit: @xlh1551
-- uses note #191355
-- uses note #191991
/-! The finite checker adapts the merged sibling proof by @aroth01, with path and tail estimates
from the merged reduction by @adammcarter. The step to the joint 19,79 case below is from
@ChristFollower873461's PR #39683 and project notes #191355 and #191991. The generalization to
two factors of five, the closed search certificate, the five-leaf estimate and proof assembly
are by @xlh1551. The kernel checks each composite witness and each abundance inequality. -/

-- The path weights and local successor cases below adapt the merged 5^2 odd-exponent proof by @aroth01.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti exists_prime_mod3 facts master_gen mersenne_bound one_add_le_B two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

-- H1 isolates the five-divisible leaves. Such a leaf has q+1 = 2^i 5^j;
-- all of them together consume at most two factors of 5.
def H1 : Prop :=
  ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ 5 ∣ q + 1 ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5)) →
    (¬ 5 ^ 3 ∣ ∏ q ∈ L, (q + 1)) → ¬ (19 ∈ L ∧ 79 ∈ L) →
    (∏ q ∈ L, (if q = 19 then (800 / 729 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤
      (800 / 729) * (500 / 498)

-- H2 is the remaining balance problem after both factors of 5 have been spent.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m : ℕ, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 5 ∉ P → 2 ^ 19 ∣ m →
    3 ∈ P → 7 ∈ P → 13 ∈ P → 19 ∈ P → 79 ∈ P →
    (∀ p ∈ P, 3 ∣ p + 1 → 1000000 ≤ p) →
    (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p →
    m ≤ A

theorem prime_large {m q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : 2 ^ 19 ∣ m) (hd : q ∣ 2 ^ m + 1) : 1000000 ≤ q := by
  obtain ⟨k, rfl⟩ := hm
  have hz : (((2 ^ (2 ^ 19 * k) + 1 : ℕ) : ZMod q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  rw [Nat.mul_comm (2 ^ 19) k, pow_mul] at hz
  let x := (2 : ZMod q) ^ k
  have hx : x ^ (2 ^ 19 : ℕ) = -1 := by
    change ((2 : ZMod q) ^ k) ^ (2 ^ 19 : ℕ) = -1
    linear_combination hz
  have hn : x ^ (2 ^ 19 : ℕ) ≠ 1 := by
    intro he
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_ofNat]; linear_combination hx - he
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 hzero))
  have he : x ^ (2 ^ (19 + 1) : ℕ) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hx]
    norm_num
  have ho := orderOf_eq_prime_pow hn he
  have hlt := ZMod.orderOf_lt hq.one_lt x
  rw [ho] at hlt
  norm_num at hlt
  omega

theorem core25_data {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : 2 ^ 19 ∣ m) (hmpos : 13 ≤ m) :
    3 ∈ P ∧ (∀ p ∈ P, 3 ∣ p + 1 → 1000000 ≤ p) ∧ 13 ∈ P ∧ 7 ∈ P := by
  obtain ⟨S1, S2, S3, -, -, -, S7, S8⟩ := facts hP (hK5 2) E
  have hmod : (2 ^ m + 1) % 3 = 2 := by
    have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 2 ^ 19) hm
    obtain ⟨k, rfl⟩ := h2
    rw [pow_mul]
    have h4 : ∀ j : ℕ, (2 ^ 2) ^ j % 3 = 1 := by
      intro j
      induction j with
      | zero => norm_num
      | succ j hj => rw [pow_succ, Nat.mul_mod, hj]; norm_num
    have := h4 k
    omega
  obtain ⟨q, hq, hd, hq3⟩ := exists_prime_mod3 _ hmod
  have hn2 : q ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right h2m).mp hd
    omega
  have hlarge := prime_large hq hn2 hm hd
  have hqP := S2 q hq hn2 (by simp; omega) hd
  have hd3 : 3 ∣ q + 1 := by omega
  have g3 := S1 3 Nat.prime_three (by decide) (by decide) q hqP hd3
  have g13 := S7 13 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have g7 := S1 7 (by norm_num) (by norm_num) (by decide) 13 g13 (by norm_num)
  refine ⟨g3, ?_, g13, g7⟩
  intro p hp hpd
  rw [S3 3 Nat.prime_three (by decide) (by decide) p hp q hqP hpd hd3]
  exact hlarge

theorem lift_exp {m r : ℕ} (h : m % 2 ^ r = 0) (hn : m % 2 ^ (r + 1) ≠ 2 ^ r) : m % 2 ^ (r + 1) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [pow_succ] at hn ⊢
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · rw [show 2 ^ r * (2 * s) = 2 ^ r * 2 * s from by ring]
    exact Nat.mul_mod_right _ _
  · exfalso
    apply hn
    rw [show 2 ^ r * (2 * s + 1) = 2 ^ r * 2 * s + 2 ^ r from by ring, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by
      have : 0 < 2 ^ r := by positivity
      omega)

theorem divisibility {m : ℕ} (hm : m % 4 = 0)
    (hs : ∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      m % 2 ^ (r + 1) ≠ 2 ^ r) : 2 ^ 19 ∣ m := by
  have h2 : m % 2 ^ 2 = 0 := hm
  have h3 := lift_exp (r := 2) h2 (hs 2 (by decide))
  have h4 := lift_exp (r := 3) h3 (hs 3 (by decide))
  have h5 := lift_exp (r := 4) h4 (hs 4 (by decide))
  have h6 := lift_exp (r := 5) h5 (hs 5 (by decide))
  have h7 := lift_exp (r := 6) h6 (hs 6 (by decide))
  have h8 := lift_exp (r := 7) h7 (hs 7 (by decide))
  have h9 := lift_exp (r := 8) h8 (hs 8 (by decide))
  have h10 := lift_exp (r := 9) h9 (hs 9 (by decide))
  have h11 := lift_exp (r := 10) h10 (hs 10 (by decide))
  have h12 := lift_exp (r := 11) h11 (hs 11 (by decide))
  have h13 := lift_exp (r := 12) h12 (hs 12 (by decide))
  have h14 := lift_exp (r := 13) h13 (hs 13 (by decide))
  have h15 := lift_exp (r := 14) h14 (hs 14 (by decide))
  have h16 := lift_exp (r := 15) h15 (hs 15 (by decide))
  have h17 := lift_exp (r := 16) h16 (hs 16 (by decide))
  have h18 := lift_exp (r := 17) h17 (hs 17 (by decide))
  have h19 := lift_exp (r := 18) h18 (hs 18 (by decide))
  exact Nat.dvd_of_mod_eq_zero h19

theorem w25_hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ 2 → c ∈ ({5} : Finset ℕ) := fun c hc hd =>
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow hd))

/-- The weights. Along a kept edge `p -> c` (`c` the least odd prime factor of `p + 1` other
than `5`) they satisfy `(1 + 1 / c) * w p ≤ w c`; elsewhere `w x = (x + 1) / (x - 1)`. -/
theorem w25_bw_of_ne {x : ℕ} (h1 : x ≠ 3) (h2 : x ≠ 7) (h3 : x ≠ 13) (h4 : x ≠ 19) (h5 : x ≠ 37)
    (h6 : x ≠ 73) (h7 : x ≠ 31) (h8 : x ≠ 61) (h9 : x ≠ 127) :
    (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  dsimp only
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_neg h9]

theorem w25_bw_big {x : ℕ} (h : 127 < x) : (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
  w25_bw_of_ne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem w25_bw_special {x : ℕ} (h : (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) x ≠ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    x = 3 ∨ x = 7 ∨ x = 13 ∨ x = 19 ∨ x = 37 ∨ x = 73 ∨ x = 31 ∨ x = 61 ∨ x = 127 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcon
  exact h (w25_bw_of_ne h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem w25_bw_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ∧ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p = ((p : ℚ) + 1) / ((p : ℚ) - 1)
  · rw [h]
    exact ⟨one_add_le_B hp, le_refl _⟩
  · rcases w25_bw_special h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num

/-- A kept parent beyond `T > 127` carries the default weight, bounded by its value at `T`. -/
theorem w25_step_big {c T p : ℕ} (hT : 127 < T) (hTp : T ≤ p)
    (hnum : (1 + 1 / (c : ℚ)) * (((T : ℚ) + 1) / ((T : ℚ) - 1)) ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c) :
    (1 + 1 / (c : ℚ)) * (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c := by
  rw [w25_bw_big (by omega)]
  exact (mul_le_mul_of_nonneg_left (B_anti (by omega) hTp) (by positivity)).trans hnum

/-- The kept parents of `19`: `37`, or at least `151`. -/
theorem w25_next19 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c') :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `37`: `73`, or at least `739`. -/
theorem w25_next37 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 37 ≤ c') :
    p = 73 ∨ 739 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `73` are at least `1459`. -/
theorem w25_next73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 73 ≤ c') :
    1459 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `31`: `61`, or at least `619`. -/
theorem w25_next31 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    p = 61 ∨ 619 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `61` are at least `487`. -/
theorem w25_next61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 61 ≤ c') :
    487 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `127` are at least `2539`. -/
theorem w25_next127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    2539 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The weights are consistent along kept edges. -/
theorem w25_h4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : 2 ^ 19 ∣ m) (hm43 : 43 ≤ m) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c := by
  intro p hp c hc hd hl hne
  obtain ⟨-, -, F3, F4, -, -, F7, F8⟩ := facts hP w25_hK E
  have hpp := (hP p hp).1
  rcases w25_bw_special hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w25_step_big (T := 1000000) (by norm_num) ((core25_data hP E hm (by omega)).2.1 p hp hd) (by norm_num)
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
theorem w25_ledger {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    {T : Finset ℕ} (hT : T ⊆ P) : ¬ 5 ^ 3 ∣ ∏ p ∈ T, (p + 1) := by
  intro h
  have h1 : 5 ^ 3 ∣ ∏ p ∈ P, (p + 1) :=
    h.trans (Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hT)
  have h2 : 5 ^ 3 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by
    rw [← E]
    exact Dvd.dvd.mul_left h1 _
  have h3 : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    have e : 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p = 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
    rw [← e]
    exact h2
  have h4 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h4 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
      (Nat.prime_five.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h5p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp h5p
    exact h5 (this ▸ hp)

theorem force_pair (hf : H1) {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : 2 ^ 19 ∣ m) (hm43 : 43 ≤ m) : 19 ∈ P ∧ 79 ∈ P := by
  classical
  by_contra hpair
  let β : ℕ → ℚ := (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP w25_hK (by norm_num) E β
    (fun p hp => w25_bw_bounds (hP p hp).1.two_le) (w25_h4 hP E hm hm43)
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



end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2

namespace UnitaryJoint
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime)
-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) || decide (3 ∣ v+1 ∧ v<1000000) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 3).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 3 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 25 * X.prod ≤ 26 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 3 == 0 then 0 else if (5 ^ 2 * succProd X) % 5 ^ 3 == 0 then 1 else 2

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 64 + 1) * 26 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 64 * 25 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 26 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  led : ¬ 5 ^ 3 ∣ ∏ p ∈ P, (p + 1)
  large : ∀ p ∈ P, 3 ∣ p + 1 → 1000000 ≤ p
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h13, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 3 ∣ 5 ^ a * s) : 5 ^ 3 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc13 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 5 ^ 3 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with (((h1 | h1) | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · exact (Nat.not_lt_of_ge (C.large p hp h1.1)) h1.2
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 25 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 26 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 26 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 25 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 26 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 25 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc13 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 3 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Search trees as data, and their checker.

/-- A search tree: `U` and `L` are the two contradictions, `W N' F t` moves the closure to `N'` (with the factors
`F`) and goes on with `t`, `B y t1 t2` splits on whether `y` is a simple prime. -/
inductive T where
  | U : T
  | L : T
  | W : ℕ → List ℕ → T → T
  | B : ℕ → T → T → T

/-- The checker of a tree at the state `X`, `Y`, `N`. -/
def chk : T → List ℕ → List ℕ → ℕ → Bool
  | T.U, X, _, _ => upOk X
  | T.L, X, _, N => lowOk X N
  | T.W N' F t, X, Y, N => winOk X Y F N N' && chk t X Y N'
  | T.B y t1 t2, X, Y, N => decide (y ∉ X) && chk t1 (y :: X) Y N && chk t2 X (y :: Y) N

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (X Y : List ℕ) (N : ℕ), chk t X Y N = true → St P X Y N → False
  | T.U, _, _, _, h, hs => up_kill C hs h
  | T.L, _, _, _, h, hs => low_kill C hs h
  | T.W N' F t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y N' h.2 (extend C hs h.1)
  | T.B y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C t2 X (y :: Y) N h.2 (excl hs hy)


end UnitaryJoint
namespace UnitaryJoint
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
theorem context_of_balance {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*26*(∏ p ∈ P, (p+1)) = 2^(m+1)*25*(∏ p ∈ P, p))
    (h5 : 5 ∉ P) (hm : 64 ≤ m) (large : ∀ p ∈ P, 3 ∣ p+1 → 1000000 ≤ p) : Ctx P m := by
  have notFive : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun hc he => hc (Finset.mem_singleton.mp he)
  have core : ∀ c : ℕ, c.Prime → c ∣ 25 → c ∈ ({5} : Finset ℕ) := by
    intro c hc hd
    have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow (show c ∣ 5^2 from hd))
    simpa using this
  obtain ⟨S1, -, S3, -, -, S6, -, S8⟩ := facts hP core E
  refine ⟨hP,E,fun c hc h2 h5 => S1 c hc h2 (notFive h5),
    fun c hc h2 h5 => S3 c hc h2 (notFive h5),fun c hc h2 h5 => S6 c hc h2 (notFive h5),
    S8 13 (by decide) (by decide) (notFive (by decide)) (by decide), ?_, large, hm⟩
  intro hd
  have hs := hd.trans (dvd_mul_left (∏ p ∈ P, (p+1)) ((2^m+1)*26))
  rw [E] at hs
  have h125 : 25 * 5 ∣ 25 * (2^(m+1) * ∏ p ∈ P, p) := by
    simpa only [show (5:ℕ)^3=25*5 by decide, mul_left_comm, mul_assoc, mul_comm] using hs
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<25) h125
  rcases Nat.prime_five.dvd_mul.mp h with h | h
  · exact (by decide : ¬5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
  · obtain ⟨p,hp,hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    exact h5 (((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp hpd) ▸ hp)

end UnitaryJoint
namespace UnitaryFiveLeaf
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti B_nonneg)
def weight (q : ℕ) : ℚ := if q = 19 then 800/729 else ((q:ℚ)+1)/((q:ℚ)-1)

/-- Every eligible leaf below 499 is 19, 79 or 199. A bounded check inspects the odd prime
factors of its successor. -/
theorem small {q : ℕ} (hq : q.Prime) (h5 : 5 ∣ q+1)
    (hw : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) (hlt : q<499) :
    q=19 ∨ q=79 ∨ q=199 := by
  have cert : ∀ n : Fin 499, n.val.Prime → 5 ∣ n.val+1 →
      (∀ c : Fin 501, c.val.Prime → c.val ≠ 2 → c.val ∣ n.val+1 → c.val=5) →
      n.val=19 ∨ n.val=79 ∨ n.val=199 := by decide +kernel
  exact cert ⟨q,hlt⟩ hq h5 (fun c => hw c.val)

theorem prod_bound {S : Finset ℕ} {b : ℚ} {d : ℕ} (hb : 1 ≤ b) (hc : S.card ≤ d)
    (hw : ∀ q ∈ S, 0 ≤ weight q ∧ weight q ≤ b) : (∏ q ∈ S, weight q) ≤ b^d := by
  calc
    _ ≤ ∏ _q ∈ S, b := Finset.prod_le_prod (fun q h => (hw q h).1) (fun q h => (hw q h).2)
    _ = b^S.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hb hc

theorem ledger : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ 5 ∣ q + 1 ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5)) →
    (¬ 5 ^ 3 ∣ ∏ q ∈ L, (q + 1)) → ¬ (19 ∈ L ∧ 79 ∈ L) →
    (∏ q ∈ L, (if q = 19 then (800 / 729 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤
      (800 / 729) * (500 / 498) := by
  intro L hL h5 hp
  change (∏ p ∈ L, weight p) ≤ _
  have hdvd : 5^L.card ∣ ∏ q ∈ L, (q+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p h => (hL p h).2.1
  have card : L.card ≤ 2 := by
    by_contra h
    exact h5 ((pow_dvd_pow 5 (by omega : 3≤L.card)).trans hdvd)
  by_cases h19 : 19 ∈ L
  · have h79 : 79 ∉ L := fun h => hp ⟨h19,h⟩
    have h199 : 199 ∉ L := by
      intro h
      have hsub : ({19,199} : Finset ℕ) ⊆ L := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h19
        · exact Finset.mem_singleton.mp hx ▸ h
      have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) hsub
      exact h5 ((by decide : 5^3 ∣ ∏ p ∈ ({19,199} : Finset ℕ), (p+1)).trans hd)
    have hbound := prod_bound (S:=L.erase 19) (b:=500/498) (d:=1) (by norm_num)
      (by rw [Finset.card_erase_of_mem h19]; omega) (fun q hq => by
        have hmem := Finset.mem_of_mem_erase hq
        have hne := Finset.ne_of_mem_erase hq
        have h499 : 499 ≤ q := by
          by_contra hh
          rcases small (hL q hmem).1 (hL q hmem).2.1 (hL q hmem).2.2 (by omega) with rfl|rfl|rfl
          · exact hne rfl
          · exact h79 hmem
          · exact h199 hmem
        rw [weight,if_neg hne]
        exact ⟨B_nonneg (by omega), by convert B_anti (by decide : 2≤499) h499 using 1 <;> norm_num⟩)
    rw [← Finset.mul_prod_erase L weight h19]
    simpa [weight, pow_one] using mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℚ)≤800/729)
  · have hbound := prod_bound (S:=L) (b:=80/78) (d:=2) (by norm_num) card (fun q hq => by
        have hne : q≠19 := fun e => h19 (e ▸ hq)
        have h79 : 79 ≤ q := by
          by_contra hh
          rcases small (hL q hq).1 (hL q hq).2.1 (hL q hq).2.2 (by omega) with h|h|h <;> omega
        rw [weight,if_neg hne]
        exact ⟨B_nonneg (by omega), by convert B_anti (by decide : 2≤79) h79 using 1 <;> norm_num⟩)
    exact hbound.trans (by norm_num)
end UnitaryFiveLeaf
namespace UnitaryJoint.Compact
open UnitaryJoint
private def G (X Y : List ℕ) (N : ℕ) := ∀ {P : Finset ℕ} {m : ℕ}, Ctx P m → St P X Y N → False
private theorem L {X Y N} (t : T) (ht : chk t X Y N = true) : G X Y N :=
  fun C hs => sound C t X Y N ht hs
private theorem W {X Y N M} (F : List ℕ) (h : winOk X Y F N M = true) (k : G X Y M) : G X Y N :=
  fun C hs => k C (extend C hs h)
private theorem B {X Y N} (p : ℕ) (h : p ∉ X) (a : G (p::X) Y N) (b : G X (p::Y) N) : G X Y N := by
  intro P m C hs
  by_cases hp : p ∈ P
  · exact a C (incl hs hp h)
  · exact b C (excl hs hp)
private def l0 : List ℕ := [3,7,13,19,79]
private def l1 : List ℕ := [5]
private def l2 : List ℕ := 31::l0
private def l3 : List ℕ := 37::l2
private def l4 : List ℕ := 61::l3
private def l5 : List ℕ := 73::l4
private def l6 : List ℕ := 127::l5
private def l7 : List ℕ := 127::l1
private def l8 : List ℕ := 157::l5
private def l9 : List ℕ := 313::l8
private def l10 : List ℕ := 313::l7
private def l11 : List ℕ := 487::l8
private def l12 : List ℕ := 487::l10
private def l13 : List ℕ := 1951::l8
private def l14 : List ℕ := 1951::l12
private def l15 : List ℕ := 5023::l8
private def l16 : List ℕ := 5023::l14
private def l17 : List ℕ := 8191::l8
private def l18 : List ℕ := 8191::l16
private def l19 : List ℕ := 9343::l8
private def l20 : List ℕ := 9343::l18
private def l21 : List ℕ := 22921::l8
private def l22 : List ℕ := 31231::l21
private def l23 : List ℕ := 45841::l22
private def l24 : List ℕ := 131071::l23
private def l25 : List ℕ := 131071::l20
private def l26 : List ℕ := 366727::l23
private def l27 : List ℕ := 366727::l25
private def l28 : List ℕ := 524287::l23
private def l29 : List ℕ := 524287::l27
private def l30 : List ℕ := 45841::l20
private def l31 : List ℕ := 31231::l20
private def l32 : List ℕ := 22921::l20
private def l33 : List ℕ := 157::l7
private def l34 : List ℕ := 73::l1
private def l35 : List ℕ := 127::l4
private def l36 : List ℕ := 157::l35
private def l37 : List ℕ := 313::l36
private def l38 : List ℕ := 487::l37
private def l39 : List ℕ := 2503::l38
private def l40 : List ℕ := 8191::l39
private def l41 : List ℕ := 9397::l40
private def l42 : List ℕ := 9397::l34
private def l43 : List ℕ := 15583::l40
private def l44 : List ℕ := 16381::l43
private def l45 : List ℕ := 16381::l42
private def l46 : List ℕ := 20023::l43
private def l47 : List ℕ := 20023::l45
private def l48 : List ℕ := 37591::l43
private def l49 : List ℕ := 75181::l48
private def l50 : List ℕ := 75181::l47
private def l51 : List ℕ := 131071::l48
private def l52 : List ℕ := 262111::l51
private def l53 : List ℕ := 262111::l50
private def l54 : List ℕ := 524287::l51
private def l55 : List ℕ := 1048447::l54
private def l56 : List ℕ := 1048447::l53
private def l57 : List ℕ := 1048573::l54
private def l58 : List ℕ := 1048573::l56
private def l59 : List ℕ := 1994623::l54
private def l60 : List ℕ := 1994623::l58
private def l61 : List ℕ := 3145721::l54
private def l62 : List ℕ := 3145721::l60
private def l63 : List ℕ := 4194271::l54
private def l64 : List ℕ := 4194271::l62
private def l65 : List ℕ := 4811647::l54
private def l66 : List ℕ := 4811647::l64
private def l67 : List ℕ := 11967743::l54
private def l68 : List ℕ := 16777183::l67
private def l69 : List ℕ := 67108351::l68
private def l70 : List ℕ := 82018303::l69
private def l71 : List ℕ := 307945471::l70
private def l72 : List ℕ := 307945471::l66
private def l73 : List ℕ := 82018303::l66
private def l74 : List ℕ := 164016583::l69
private def l75 : List ℕ := 164016583::l73
private def l76 : List ℕ := 67108351::l66
private def l77 : List ℕ := 16777183::l66
private def l78 : List ℕ := 11967743::l66
private def l79 : List ℕ := 14434943::l54
private def l80 : List ℕ := 16777183::l79
private def l81 : List ℕ := 67108351::l80
private def l82 : List ℕ := 82018303::l81
private def l83 : List ℕ := 82018303::l78
private def l84 : List ℕ := 67108351::l78
private def l85 : List ℕ := 16777183::l78
private def l86 : List ℕ := 14434943::l78
private def l87 : List ℕ := 15378431::l54
private def l88 : List ℕ := 15378431::l86
private def l89 : List ℕ := 16777183::l54
private def l90 : List ℕ := 16777183::l88
private def l91 : List ℕ := 524287::l53
private def l92 : List ℕ := 1048447::l51
private def l93 : List ℕ := 1994623::l92
private def l94 : List ℕ := 2096893::l93
private def l95 : List ℕ := 4194271::l94
private def l96 : List ℕ := 4194271::l91
private def l97 : List ℕ := 4811647::l94
private def l98 : List ℕ := 4811647::l96
private def l99 : List ℕ := 12581357::l94
private def l100 : List ℕ := 12581357::l98
private def l101 : List ℕ := 14434943::l94
private def l102 : List ℕ := 14434943::l100
private def l103 : List ℕ := 2096893::l91
private def l104 : List ℕ := 4194271::l93
private def l105 : List ℕ := 4811647::l104
private def l106 : List ℕ := 4811647::l103
private def l107 : List ℕ := 4194271::l103
private def l108 : List ℕ := 1994623::l91
private def l109 : List ℕ := 2096893::l92
private def l110 : List ℕ := 4194271::l109
private def l111 : List ℕ := 4811647::l110
private def l112 : List ℕ := 4811647::l108
private def l113 : List ℕ := 4194271::l108
private def l114 : List ℕ := 2096893::l108
private def l115 : List ℕ := 1048447::l91
private def l116 : List ℕ := 131071::l50
private def l117 : List ℕ := 262111::l48
private def l118 : List ℕ := 524221::l117
private def l119 : List ℕ := 524287::l118
private def l120 : List ℕ := 1048573::l119
private def l121 : List ℕ := 1048573::l116
private def l122 : List ℕ := 524287::l116
private def l123 : List ℕ := 524221::l116
private def l124 : List ℕ := 262111::l116
private def l125 : List ℕ := 37591::l47
private def l126 : List ℕ := 131071::l43
private def l127 : List ℕ := 185221::l126
private def l128 : List ℕ := 262111::l127
private def l129 : List ℕ := 262111::l125
private def l130 : List ℕ := 185221::l125
private def l131 : List ℕ := 131071::l125
private def l132 : List ℕ := 15583::l42
private def l133 : List ℕ := 16381::l40
private def l134 : List ℕ := 20023::l133
private def l135 : List ℕ := 20023::l132
private def l136 : List ℕ := 36037::l133
private def l137 : List ℕ := 72073::l136
private def l138 : List ℕ := 72073::l135
private def l139 : List ℕ := 131071::l136
private def l140 : List ℕ := 524287::l139
private def l141 : List ℕ := 1048573::l140
private def l142 : List ℕ := 1153183::l141
private def l143 : List ℕ := 4194271::l142
private def l144 : List ℕ := 6291437::l143
private def l145 : List ℕ := 6291437::l138
private def l146 : List ℕ := 7629143::l143
private def l147 : List ℕ := 7629143::l145
private def l148 : List ℕ := 10172191::l143
private def l149 : List ℕ := 10172191::l147
private def l150 : List ℕ := 12482321::l143
private def l151 : List ℕ := 12482321::l149
private def l152 : List ℕ := 15378431::l143
private def l153 : List ℕ := 33548287::l152
private def l154 : List ℕ := 33548287::l151
private def l155 : List ℕ := 33554167::l152
private def l156 : List ℕ := 61513723::l155
private def l157 : List ℕ := 61513723::l154
private def l158 : List ℕ := 66572383::l155
private def l159 : List ℕ := 66572383::l157
private def l160 : List ℕ := 33554167::l154
private def l161 : List ℕ := 15378431::l151
private def l162 : List ℕ := 33548287::l143
private def l163 : List ℕ := 33554167::l162
private def l164 : List ℕ := 49938431::l163
private def l165 : List ℕ := 49938431::l161
private def l166 : List ℕ := 33554167::l161
private def l167 : List ℕ := 33548287::l161
private def l168 : List ℕ := 4194271::l138
private def l169 : List ℕ := 6291437::l142
private def l170 : List ℕ := 6291437::l168
private def l171 : List ℕ := 7629143::l142
private def l172 : List ℕ := 7629143::l170
private def l173 : List ℕ := 10172191::l142
private def l174 : List ℕ := 10172191::l172
private def l175 : List ℕ := 1153183::l138
private def l176 : List ℕ := 4194271::l141
private def l177 : List ℕ := 6291437::l176
private def l178 : List ℕ := 6291437::l175
private def l179 : List ℕ := 4194271::l175
private def l180 : List ℕ := 1048573::l138
private def l181 : List ℕ := 1153183::l140
private def l182 : List ℕ := 3145721::l181
private def l183 : List ℕ := 3145721::l180
private def l184 : List ℕ := 1153183::l180
private def l185 : List ℕ := 524287::l138
private def l186 : List ℕ := 131071::l138
private def l187 : List ℕ := 36037::l135
private def l188 : List ℕ := 37591::l133
private def l189 : List ℕ := 37591::l187
private def l190 : List ℕ := 16381::l132
private def l191 : List ℕ := 20023::l40
private def l192 : List ℕ := 36037::l191
private def l193 : List ℕ := 72073::l192
private def l194 : List ℕ := 131071::l193
private def l195 : List ℕ := 160183::l194
private def l196 : List ℕ := 160183::l190
private def l197 : List ℕ := 262111::l194
private def l198 : List ℕ := 262111::l196
private def l199 : List ℕ := 524287::l194
private def l200 : List ℕ := 524287::l198
private def l201 : List ℕ := 1048447::l194
private def l202 : List ℕ := 2096893::l201
private def l203 : List ℕ := 2096893::l200
private def l204 : List ℕ := 2562943::l201
private def l205 : List ℕ := 2562943::l203
private def l206 : List ℕ := 4194271::l201
private def l207 : List ℕ := 5085841::l206
private def l208 : List ℕ := 5085841::l205
private def l209 : List ℕ := 6290681::l206
private def l210 : List ℕ := 6290681::l208
private def l211 : List ℕ := 9225343::l206
private def l212 : List ℕ := 9225343::l210
private def l213 : List ℕ := 27676031::l206
private def l214 : List ℕ := 27676031::l212
private def l215 : List ℕ := 30755327::l206
private def l216 : List ℕ := 30755327::l214
private def l217 : List ℕ := 4194271::l205
private def l218 : List ℕ := 5085841::l201
private def l219 : List ℕ := 6290681::l218
private def l220 : List ℕ := 6290681::l217
private def l221 : List ℕ := 9225343::l218
private def l222 : List ℕ := 40686727::l221
private def l223 : List ℕ := 40686727::l220
private def l224 : List ℕ := 55352057::l221
private def l225 : List ℕ := 55352057::l223
private def l226 : List ℕ := 61030091::l221
private def l227 : List ℕ := 61030091::l225
private def l228 : List ℕ := 67108351::l221
private def l229 : List ℕ := 162746911::l228
private def l230 : List ℕ := 402603647::l229
private def l231 : List ℕ := 402603647::l227
private def l232 : List ℕ := 162746911::l227
private def l233 : List ℕ := 67108351::l227
private def l234 : List ℕ := 9225343::l220
private def l235 : List ℕ := 5085841::l217
private def l236 : List ℕ := 6290681::l201
private def l237 : List ℕ := 6290681::l235
private def l238 : List ℕ := 9225343::l201
private def l239 : List ℕ := 9225343::l237
private def l240 : List ℕ := 1048447::l200
private def l241 : List ℕ := 131071::l190
private def l242 : List ℕ := 160183::l193
private def l243 : List ℕ := 262111::l242
private def l244 : List ℕ := 262111::l241
private def l245 : List ℕ := 524287::l242
private def l246 : List ℕ := 524287::l244
private def l247 : List ℕ := 160183::l241
private def l248 : List ℕ := 262111::l193
private def l249 : List ℕ := 524221::l248
private def l250 : List ℕ := 524287::l249
private def l251 : List ℕ := 1048573::l250
private def l252 : List ℕ := 2562943::l251
private def l253 : List ℕ := 2562943::l247
private def l254 : List ℕ := 5085841::l251
private def l255 : List ℕ := 6291437::l254
private def l256 : List ℕ := 6291437::l253
private def l257 : List ℕ := 9225343::l254
private def l258 : List ℕ := 40686727::l257
private def l259 : List ℕ := 40686727::l256
private def l260 : List ℕ := 9225343::l256
private def l261 : List ℕ := 5085841::l253
private def l262 : List ℕ := 1048573::l247
private def l263 : List ℕ := 524287::l247
private def l264 : List ℕ := 524221::l247
private def l265 : List ℕ := 262111::l247
private def l266 : List ℕ := 72073::l190
private def l267 : List ℕ := 131071::l192
private def l268 : List ℕ := 160183::l267
private def l269 : List ℕ := 262111::l268
private def l270 : List ℕ := 524221::l269
private def l271 : List ℕ := 524287::l270
private def l272 : List ℕ := 1048573::l271
private def l273 : List ℕ := 1153183::l272
private def l274 : List ℕ := 1153183::l266
private def l275 : List ℕ := 1281463::l272
private def l276 : List ℕ := 1281463::l274
private def l277 : List ℕ := 3844391::l272
private def l278 : List ℕ := 3844391::l276
private def l279 : List ℕ := 4194271::l272
private def l280 : List ℕ := 6291437::l279
private def l281 : List ℕ := 6291437::l278
private def l282 : List ℕ := 13838207::l279
private def l283 : List ℕ := 13838207::l281
private def l284 : List ℕ := 15377567::l279
private def l285 : List ℕ := 15377567::l283
private def l286 : List ℕ := 4194271::l278
private def l287 : List ℕ := 1048573::l266
private def l288 : List ℕ := 1153183::l271
private def l289 : List ℕ := 1281463::l288
private def l290 : List ℕ := 1281463::l287
private def l291 : List ℕ := 3145721::l288
private def l292 : List ℕ := 3145721::l290
private def l293 : List ℕ := 3844391::l288
private def l294 : List ℕ := 3844391::l292
private def l295 : List ℕ := 4194271::l288
private def l296 : List ℕ := 4194271::l294
private def l297 : List ℕ := 1153183::l287
private def l298 : List ℕ := 1281463::l271
private def l299 : List ℕ := 3145721::l298
private def l300 : List ℕ := 3145721::l297
private def l301 : List ℕ := 4194271::l298
private def l302 : List ℕ := 4194271::l300
private def l303 : List ℕ := 1281463::l297
private def l304 : List ℕ := 524287::l266
private def l305 : List ℕ := 524221::l266
private def l306 : List ℕ := 524287::l269
private def l307 : List ℕ := 1048573::l306
private def l308 : List ℕ := 1153183::l307
private def l309 : List ℕ := 1153183::l305
private def l310 : List ℕ := 1048573::l305
private def l311 : List ℕ := 524287::l305
private def l312 : List ℕ := 262111::l266
private def l313 : List ℕ := 524287::l268
private def l314 : List ℕ := 1048447::l313
private def l315 : List ℕ := 1048573::l314
private def l316 : List ℕ := 1153183::l315
private def l317 : List ℕ := 1153183::l312
private def l318 : List ℕ := 1048573::l312
private def l319 : List ℕ := 1153183::l314
private def l320 : List ℕ := 1153183::l318
private def l321 : List ℕ := 1048447::l312
private def l322 : List ℕ := 524287::l312
private def l323 : List ℕ := 160183::l266
private def l324 : List ℕ := 262111::l267
private def l325 : List ℕ := 524221::l324
private def l326 : List ℕ := 524221::l323
private def l327 : List ℕ := 262111::l323
private def l328 : List ℕ := 131071::l266
private def l329 : List ℕ := 160183::l192
private def l330 : List ℕ := 262111::l329
private def l331 : List ℕ := 262111::l328
private def l332 : List ℕ := 160183::l328
private def l333 : List ℕ := 36037::l190
private def l334 : List ℕ := 37591::l191
private def l335 : List ℕ := 75181::l334
private def l336 : List ℕ := 131071::l335
private def l337 : List ℕ := 160183::l336
private def l338 : List ℕ := 160183::l333
private def l339 : List ℕ := 262111::l336
private def l340 : List ℕ := 262111::l338
private def l341 : List ℕ := 524287::l336
private def l342 : List ℕ := 1048447::l341
private def l343 : List ℕ := 1048573::l342
private def l344 : List ℕ := 1048573::l340
private def l345 : List ℕ := 2096893::l342
private def l346 : List ℕ := 2096893::l344
private def l347 : List ℕ := 2405791::l342
private def l348 : List ℕ := 2405791::l346
private def l349 : List ℕ := 2562943::l342
private def l350 : List ℕ := 2562943::l348
private def l351 : List ℕ := 3145721::l342
private def l352 : List ℕ := 3145721::l350
private def l353 : List ℕ := 4194271::l342
private def l354 : List ℕ := 4194271::l352
private def l355 : List ℕ := 6290681::l342
private def l356 : List ℕ := 6290681::l354
private def l357 : List ℕ := 9623167::l342
private def l358 : List ℕ := 16777183::l357
private def l359 : List ℕ := 16777183::l356
private def l360 : List ℕ := 19502401::l357
private def l361 : List ℕ := 19502401::l359
private def l362 : List ℕ := 30755327::l357
private def l363 : List ℕ := 30755327::l361
private def l364 : List ℕ := 41007103::l357
private def l365 : List ℕ := 67108351::l364
private def l366 : List ℕ := 230956007::l365
private def l367 : List ℕ := 230956007::l363
private def l368 : List ℕ := 246042617::l365
private def l369 : List ℕ := 246042617::l367
private def l370 : List ℕ := 402603647::l365
private def l371 : List ℕ := 402603647::l369
private def l372 : List ℕ := 67108351::l363
private def l373 : List ℕ := 41007103::l363
private def l374 : List ℕ := 9623167::l356
private def l375 : List ℕ := 16777183::l342
private def l376 : List ℕ := 19502401::l375
private def l377 : List ℕ := 19502401::l374
private def l378 : List ℕ := 16777183::l374
private def l379 : List ℕ := 1048447::l340
private def l380 : List ℕ := 1048573::l341
private def l381 : List ℕ := 2405791::l380
private def l382 : List ℕ := 2405791::l379
private def l383 : List ℕ := 2562943::l380
private def l384 : List ℕ := 2562943::l382
private def l385 : List ℕ := 4194271::l380
private def l386 : List ℕ := 4194271::l384
private def l387 : List ℕ := 6291437::l380
private def l388 : List ℕ := 6291437::l386
private def l389 : List ℕ := 9623167::l380
private def l390 : List ℕ := 19502401::l389
private def l391 : List ℕ := 19502401::l388
private def l392 : List ℕ := 30755327::l389
private def l393 : List ℕ := 30755327::l391
private def l394 : List ℕ := 41007103::l389
private def l395 : List ℕ := 47868203::l394
private def l396 : List ℕ := 47868203::l393
private def l397 : List ℕ := 67108351::l394
private def l398 : List ℕ := 230956007::l397
private def l399 : List ℕ := 230956007::l396
private def l400 : List ℕ := 246042617::l397
private def l401 : List ℕ := 246042617::l399
private def l402 : List ℕ := 536866807::l397
private def l403 : List ℕ := 536866807::l401
private def l404 : List ℕ := 67108351::l396
private def l405 : List ℕ := 41007103::l393
private def l406 : List ℕ := 47868203::l389
private def l407 : List ℕ := 47868203::l405
private def l408 : List ℕ := 9623167::l388
private def l409 : List ℕ := 1048573::l379
private def l410 : List ℕ := 2405791::l341
private def l411 : List ℕ := 2562943::l410
private def l412 : List ℕ := 3145721::l411
private def l413 : List ℕ := 3145721::l409
private def l414 : List ℕ := 4194271::l411
private def l415 : List ℕ := 4811581::l414
private def l416 : List ℕ := 4811581::l413
private def l417 : List ℕ := 15377657::l414
private def l418 : List ℕ := 15377657::l416
private def l419 : List ℕ := 16777183::l414
private def l420 : List ℕ := 33554167::l419
private def l421 : List ℕ := 33554167::l418
private def l422 : List ℕ := 47868203::l419
private def l423 : List ℕ := 47868203::l421
private def l424 : List ℕ := 100663097::l419
private def l425 : List ℕ := 100663097::l423
private def l426 : List ℕ := 765891263::l419
private def l427 : List ℕ := 765891263::l425
private def l428 : List ℕ := 1231764991::l419
private def l429 : List ℕ := 1231764991::l427
private def l430 : List ℕ := 1610416127::l419
private def l431 : List ℕ := 1610416127::l429
private def l432 : List ℕ := 1610600063::l419
private def l433 : List ℕ := 1610600063::l431
private def l434 : List ℕ := 2147483647::l419
private def l435 : List ℕ := 3221200127::l434
private def l436 : List ℕ := 3221200127::l433
private def l437 : List ℕ := 4085219953::l434
private def l438 : List ℕ := 4085219953::l436
private def l439 : List ℕ := 7390589951::l434
private def l440 : List ℕ := 7390589951::l438
private def l441 : List ℕ := 12254260223::l434
private def l442 : List ℕ := 12254260223::l440
private def l443 : List ℕ := 14977838891::l434
private def l444 : List ℕ := 14977838891::l442
private def l445 : List ℕ := 15746721791::l434
private def l446 : List ℕ := 15746721791::l444
private def l447 : List ℕ := 19708239871::l434
private def l448 : List ℕ := 19708239871::l446
private def l449 : List ℕ := 29955677783::l434
private def l450 : List ℕ := 29955677783::l448
private def l451 : List ℕ := 37491846943::l434
private def l452 : List ℕ := 37491846943::l450
private def l453 : List ℕ := 39411668161::l434
private def l454 : List ℕ := 39411668161::l452
private def l455 : List ℕ := 2147483647::l433
private def l456 : List ℕ := 3221200127::l419
private def l457 : List ℕ := 3221200127::l455
private def l458 : List ℕ := 16777183::l418
private def l459 : List ℕ := 33554167::l414
private def l460 : List ℕ := 47868203::l459
private def l461 : List ℕ := 47868203::l458
private def l462 : List ℕ := 33554167::l458
private def l463 : List ℕ := 4194271::l413
private def l464 : List ℕ := 4811581::l411
private def l465 : List ℕ := 9623161::l464
private def l466 : List ℕ := 9623161::l463
private def l467 : List ℕ := 15377657::l464
private def l468 : List ℕ := 15377657::l466
private def l469 : List ℕ := 16777183::l464
private def l470 : List ℕ := 47868203::l469
private def l471 : List ℕ := 47868203::l468
private def l472 : List ℕ := 67108351::l469
private def l473 : List ℕ := 100663097::l472
private def l474 : List ℕ := 100663097::l471
private def l475 : List ℕ := 153970591::l472
private def l476 : List ℕ := 153970591::l474
private def l477 : List ℕ := 67108351::l471
private def l478 : List ℕ := 16777183::l468
private def l479 : List ℕ := 4811581::l463
private def l480 : List ℕ := 2562943::l409
private def l481 : List ℕ := 3145721::l410
private def l482 : List ℕ := 4194271::l481
private def l483 : List ℕ := 4194271::l480
private def l484 : List ℕ := 4811581::l481
private def l485 : List ℕ := 9623161::l484
private def l486 : List ℕ := 19502401::l485
private def l487 : List ℕ := 67108351::l486
private def l488 : List ℕ := 67108351::l483
private def l489 : List ℕ := 76985287::l486
private def l490 : List ℕ := 76985287::l488
private def l491 : List ℕ := 156019207::l486
private def l492 : List ℕ := 156019207::l490
private def l493 : List ℕ := 19502401::l483
private def l494 : List ℕ := 41007103::l485
private def l495 : List ℕ := 41007103::l493
private def l496 : List ℕ := 9623161::l483
private def l497 : List ℕ := 4811581::l483
private def l498 : List ℕ := 3145721::l480
private def l499 : List ℕ := 4194271::l410
private def l500 : List ℕ := 4811581::l499
private def l501 : List ℕ := 9623161::l500
private def l502 : List ℕ := 16777183::l501
private def l503 : List ℕ := 19502401::l502
private def l504 : List ℕ := 19502401::l498
private def l505 : List ℕ := 30755327::l502
private def l506 : List ℕ := 30755327::l504
private def l507 : List ℕ := 33554167::l502
private def l508 : List ℕ := 41007103::l507
private def l509 : List ℕ := 47868203::l508
private def l510 : List ℕ := 47868203::l506
private def l511 : List ℕ := 76985287::l508
private def l512 : List ℕ := 100663097::l511
private def l513 : List ℕ := 100663097::l510
private def l514 : List ℕ := 76985287::l510
private def l515 : List ℕ := 41007103::l506
private def l516 : List ℕ := 33554167::l506
private def l517 : List ℕ := 16777183::l498
private def l518 : List ℕ := 19502401::l501
private def l519 : List ℕ := 19502401::l517
private def l520 : List ℕ := 30755327::l501
private def l521 : List ℕ := 30755327::l519
private def l522 : List ℕ := 33554167::l501
private def l523 : List ℕ := 33554167::l521
private def l524 : List ℕ := 9623161::l498
private def l525 : List ℕ := 16777183::l500
private def l526 : List ℕ := 19502401::l525
private def l527 : List ℕ := 19502401::l524
private def l528 : List ℕ := 16777183::l524
private def l529 : List ℕ := 4811581::l498
private def l530 : List ℕ := 4194271::l498
private def l531 : List ℕ := 4811581::l410
private def l532 : List ℕ := 9623161::l531
private def l533 : List ℕ := 9623161::l530
private def l534 : List ℕ := 4811581::l530
private def l535 : List ℕ := 2405791::l409
private def l536 : List ℕ := 2562943::l341
private def l537 : List ℕ := 3145721::l536
private def l538 : List ℕ := 3145721::l535
private def l539 : List ℕ := 4194271::l536
private def l540 : List ℕ := 4194271::l538
private def l541 : List ℕ := 2562943::l535
private def l542 : List ℕ := 3145721::l341
private def l543 : List ℕ := 3145721::l541
private def l544 : List ℕ := 524287::l340
private def l545 : List ℕ := 1048447::l336
private def l546 : List ℕ := 2096893::l545
private def l547 : List ℕ := 2405791::l546
private def l548 : List ℕ := 2562943::l547
private def l549 : List ℕ := 4194271::l548
private def l550 : List ℕ := 4194271::l544
private def l551 : List ℕ := 2562943::l544
private def l552 : List ℕ := 2405791::l544
private def l553 : List ℕ := 2096893::l544
private def l554 : List ℕ := 2405791::l545
private def l555 : List ℕ := 2562943::l554
private def l556 : List ℕ := 2562943::l553
private def l557 : List ℕ := 2405791::l553
private def l558 : List ℕ := 1048447::l544
private def l559 : List ℕ := 131071::l333
private def l560 : List ℕ := 160183::l335
private def l561 : List ℕ := 262111::l560
private def l562 : List ℕ := 262111::l559
private def l563 : List ℕ := 524287::l560
private def l564 : List ℕ := 1048447::l563
private def l565 : List ℕ := 1048573::l564
private def l566 : List ℕ := 1281463::l565
private def l567 : List ℕ := 1281463::l562
private def l568 : List ℕ := 2096893::l565
private def l569 : List ℕ := 2405791::l568
private def l570 : List ℕ := 2405791::l567
private def l571 : List ℕ := 3844391::l568
private def l572 : List ℕ := 3844391::l570
private def l573 : List ℕ := 6291437::l568
private def l574 : List ℕ := 6291437::l572
private def l575 : List ℕ := 9623167::l568
private def l576 : List ℕ := 12581357::l575
private def l577 : List ℕ := 12581357::l574
private def l578 : List ℕ := 15377567::l575
private def l579 : List ℕ := 15377567::l577
private def l580 : List ℕ := 61510271::l575
private def l581 : List ℕ := 61510271::l579
private def l582 : List ℕ := 123020543::l575
private def l583 : List ℕ := 123020543::l581
private def l584 : List ℕ := 156018241::l575
private def l585 : List ℕ := 156018241::l583
private def l586 : List ℕ := 230956007::l575
private def l587 : List ℕ := 230956007::l585
private def l588 : List ℕ := 246041087::l575
private def l589 : List ℕ := 246041087::l587
private def l590 : List ℕ := 2147477503::l575
private def l591 : List ℕ := 2147477503::l589
private def l592 : List ℕ := 9623167::l574
private def l593 : List ℕ := 2096893::l567
private def l594 : List ℕ := 2405791::l565
private def l595 : List ℕ := 3844391::l594
private def l596 : List ℕ := 3844391::l593
private def l597 : List ℕ := 4811581::l594
private def l598 : List ℕ := 4811581::l596
private def l599 : List ℕ := 6290681::l594
private def l600 : List ℕ := 6290681::l598
private def l601 : List ℕ := 6291437::l594
private def l602 : List ℕ := 156018241::l601
private def l603 : List ℕ := 156018241::l600
private def l604 : List ℕ := 6291437::l600
private def l605 : List ℕ := 2405791::l593
private def l606 : List ℕ := 1048573::l562
private def l607 : List ℕ := 1281463::l564
private def l608 : List ℕ := 2096893::l607
private def l609 : List ℕ := 2096893::l606
private def l610 : List ℕ := 2405791::l607
private def l611 : List ℕ := 3145721::l610
private def l612 : List ℕ := 3145721::l609
private def l613 : List ℕ := 4811581::l610
private def l614 : List ℕ := 4811581::l612
private def l615 : List ℕ := 2405791::l609
private def l616 : List ℕ := 1281463::l606
private def l617 : List ℕ := 2096893::l564
private def l618 : List ℕ := 2405791::l617
private def l619 : List ℕ := 3145721::l618
private def l620 : List ℕ := 3145721::l616
private def l621 : List ℕ := 3844391::l618
private def l622 : List ℕ := 4811581::l621
private def l623 : List ℕ := 4811581::l620
private def l624 : List ℕ := 3844391::l620
private def l625 : List ℕ := 2405791::l616
private def l626 : List ℕ := 2096893::l616
private def l627 : List ℕ := 2405791::l564
private def l628 : List ℕ := 3145721::l627
private def l629 : List ℕ := 3145721::l626
private def l630 : List ℕ := 2405791::l626
private def l631 : List ℕ := 1048447::l562
private def l632 : List ℕ := 1048573::l563
private def l633 : List ℕ := 1281463::l632
private def l634 : List ℕ := 2405791::l633
private def l635 : List ℕ := 4811581::l634
private def l636 : List ℕ := 6291437::l635
private def l637 : List ℕ := 6291437::l631
private def l638 : List ℕ := 9623161::l635
private def l639 : List ℕ := 47868203::l638
private def l640 : List ℕ := 76985287::l639
private def l641 : List ℕ := 76985287::l637
private def l642 : List ℕ := 164027263::l639
private def l643 : List ℕ := 164027263::l641
private def l644 : List ℕ := 47868203::l637
private def l645 : List ℕ := 9623161::l637
private def l646 : List ℕ := 4811581::l631
private def l647 : List ℕ := 2405791::l631
private def l648 : List ℕ := 1281463::l631
private def l649 : List ℕ := 1048573::l631
private def l650 : List ℕ := 1281463::l563
private def l651 : List ℕ := 1281463::l649
private def l652 : List ℕ := 524287::l562
private def l653 : List ℕ := 160183::l559
private def l654 : List ℕ := 262111::l335
private def l655 : List ℕ := 524221::l654
private def l656 : List ℕ := 524287::l655
private def l657 : List ℕ := 1048573::l656
private def l658 : List ℕ := 1048573::l653
private def l659 : List ℕ := 524287::l653
private def l660 : List ℕ := 524221::l653
private def l661 : List ℕ := 262111::l653
private def l662 : List ℕ := 75181::l333
private def l663 : List ℕ := 131071::l334
private def l664 : List ℕ := 160183::l663
private def l665 : List ℕ := 262111::l664
private def l666 : List ℕ := 524221::l665
private def l667 : List ℕ := 524287::l666
private def l668 : List ℕ := 1048573::l667
private def l669 : List ℕ := 1281463::l668
private def l670 : List ℕ := 1281463::l662
private def l671 : List ℕ := 1048573::l662
private def l672 : List ℕ := 1281463::l667
private def l673 : List ℕ := 1281463::l671
private def l674 : List ℕ := 524287::l662
private def l675 : List ℕ := 524221::l662
private def l676 : List ℕ := 524287::l665
private def l677 : List ℕ := 1048573::l676
private def l678 : List ℕ := 1048573::l675
private def l679 : List ℕ := 524287::l675
private def l680 : List ℕ := 262111::l662
private def l681 : List ℕ := 524287::l664
private def l682 : List ℕ := 1048447::l681
private def l683 : List ℕ := 1048447::l680
private def l684 : List ℕ := 524287::l680
private def l685 : List ℕ := 160183::l662
private def l686 : List ℕ := 131071::l662
private def l687 : List ℕ := 160183::l334
private def l688 : List ℕ := 160183::l686
private def l689 : List ℕ := 37591::l333
private def l690 : List ℕ := 20023::l190
private def l691 : List ℕ := 8191::l34
private def l692 : List ℕ := 9397::l39
private def l693 : List ℕ := 15583::l692
private def l694 : List ℕ := 18793::l693
private def l695 : List ℕ := 18793::l691
private def l696 : List ℕ := 20023::l693
private def l697 : List ℕ := 131071::l696
private def l698 : List ℕ := 131071::l695
private def l699 : List ℕ := 160183::l696
private def l700 : List ℕ := 160183::l698
private def l701 : List ℕ := 524287::l696
private def l702 : List ℕ := 1048573::l701
private def l703 : List ℕ := 1048573::l700
private def l704 : List ℕ := 1994623::l701
private def l705 : List ℕ := 1994623::l703
private def l706 : List ℕ := 2562943::l701
private def l707 : List ℕ := 2562943::l705
private def l708 : List ℕ := 3145721::l701
private def l709 : List ℕ := 3145721::l707
private def l710 : List ℕ := 4811263::l701
private def l711 : List ℕ := 4811263::l709
private def l712 : List ℕ := 11967743::l701
private def l713 : List ℕ := 11967743::l711
private def l714 : List ℕ := 14433791::l701
private def l715 : List ℕ := 14433791::l713
private def l716 : List ℕ := 524287::l700
private def l717 : List ℕ := 20023::l695
private def l718 : List ℕ := 15583::l691
private def l719 : List ℕ := 18793::l692
private def l720 : List ℕ := 20023::l719
private def l721 : List ℕ := 131071::l720
private def l722 : List ℕ := 131071::l718
private def l723 : List ℕ := 150343::l720
private def l724 : List ℕ := 150343::l722
private def l725 : List ℕ := 20023::l718
private def l726 : List ℕ := 18793::l718
private def l727 : List ℕ := 9397::l691
private def l728 : List ℕ := 2503::l34
private def l729 : List ℕ := 8191::l38
private def l730 : List ℕ := 8191::l728
private def l731 : List ℕ := 487::l34
private def l732 : List ℕ := 313::l34
private def l733 : List ℕ := 157::l34
private def l734 : List ℕ := 127::l34
private def l735 : List ℕ := 61::l1
private def l736 : List ℕ := 37::l1
private def l737 : List ℕ := 61::l2
private def l738 : List ℕ := 61::l736
private def l739 : List ℕ := 31::l1
private theorem p0 : G l6 l1 65 := L .U (by decide +kernel)
private theorem p1 : G l9 l7 257 := L .U (by decide +kernel)
private theorem p2 : G l11 l10 257 := L .U (by decide +kernel)
private theorem p3 : G l13 l12 1025 := L .U (by decide +kernel)
private theorem p4 : G l15 l14 4097 := L .U (by decide +kernel)
private theorem p5 : G l17 l16 4097 := L .U (by decide +kernel)
private theorem p6 : G l19 l18 8193 := L .U (by decide +kernel)
private theorem p7 : G l24 l20 65537 := L .U (by decide +kernel)
private theorem p8 : G l26 l25 262145 := L (.B 524287 .U (.W 524289 [3] (.W 1048577 [3,7,97] (.W 2097153 [3,7,71,373] (.W 4194305 [3,5,7,13,17] (.W 8388609 [3,5,19,47,103] (.B 8801447 (.W 16777217 [3,11] (.W 33554433 [3,31] .L)) (.B 11992703 (.W 16777217 [3,1567] (.W 33554433 [3,31] .L)) (.W 16777217 [3,11,1567] (.W 33554433 [3,5,19,29,31] .L)))))))))) (by decide +kernel)
private theorem p9 : G l28 l27 262145 := L (.W 524289 [3] (.B 1048573 (.W 1048577 [3,97] (.B 1466911 .U (.W 2097153 [3,5,7,71,373] (.W 4194305 [3,5,7,13] (.B 5867647 (.B 6291437 .U (.W 8388609 [3,5,7,47,103] (.B 11992703 (.W 16777217 [3,19] (.W 33554433 [3,5,31] (.W 67108865 [3,5,7] (.W 134217729 [3,7,13] (.W 268435457 [3,7,61] (.W 536870913 [3,5,233] .L)))))) (.W 16777217 [3,5,11,19] (.W 33554433 [3,5,13,19,29,31] (.W 67108865 [3,5,19,53,163,7669] (.W 134217729 [3,5,7,13,19,23,1429] .L))))))) (.B 6291437 (.W 8388609 [3,47] (.W 16777217 [3,11] (.W 33554433 [3,17,19,31] (.W 67108865 [3,19] (.W 134217729 [3,7,11,29] .L))))) (.W 8388609 [3,5,7,47,103] (.B 11992703 (.W 16777217 [3] (.W 33554433 [3,5,17,31] (.W 67108865 [3,7] .L))) (.W 16777217 [3,5,7,11] (.W 33554433 [3,5,13,17,19,29,31,53] (.W 67108865 [3,5,19,53,67,7669] .L))))))))))) (.W 1048577 [3,97] (.B 1466911 (.W 2097153 [3,7,71,373] (.B 3145721 (.W 4194305 [3,7,11] (.W 8388609 [3,47] (.W 16777217 [3,11,17,19] (.W 33554433 [3,31] (.B 46941151 (.W 67108865 [3,5,19] .L) (.W 67108865 [3,5,19] .L)))))) (.W 4194305 [3,5,7,11,13] (.W 8388609 [3,5,23,47,103] (.B 11992703 (.B 16777183 (.W 16777217 [3,17] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,17] (.W 33554433 [3,31] .L))) (.B 16777183 (.W 16777217 [3,5,11,17] (.B 17602931 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,19,29,31] .L))) (.W 16777217 [3,5,11,17,47] (.B 17602931 (.W 33554433 [3,31] .L) (.W 33554433 [3,5,19,29,31] .L))))))))) (.W 2097153 [3,7,71,373] (.B 3145721 (.W 4194305 [3,7] (.B 5867647 (.W 8388609 [3,47] (.W 16777217 [3,11,19] .L)) (.W 8388609 [3,47] (.W 16777217 [3,11,19] .L)))) (.W 4194305 [3,5,7,13] (.B 5867647 (.W 8388609 [3,5,23,47,103] (.B 11992703 (.B 16777183 (.W 16777217 [3,19] .L) (.W 16777217 [3,19] .L)) (.B 16777183 (.W 16777217 [3,11,19] .L) (.W 16777217 [3,11,19,47] .L)))) (.W 8388609 [3,5,23,47,103] (.B 11992703 (.B 16777183 (.W 16777217 [3] .L) (.W 16777217 [3] .L)) (.B 16777183 (.W 16777217 [3,7,11] .L) (.W 16777217 [3,7,11,47] .L)))))))))))) (by decide +kernel)
private theorem p10 : G l23 l29 262145 := L (.W 524289 [3] (.W 1048577 [3,97] (.B 1466911 (.W 2097153 [3,7,71,373] (.W 4194305 [3,5,7,11,13] .L)) (.W 2097153 [3,7,71,373] (.W 4194305 [3,5,7,13] .L))))) (by decide +kernel)
private theorem p11 : G l23 l27 262145 := B 524287 (by decide) p9 p10
private theorem p12 : G l23 l25 262145 := B 366727 (by decide) p8 p11
private theorem p13 : G l23 l25 131073 := W [3,13] (by decide +kernel) p12
private theorem p14 : G l23 l25 65537 := W [3,17] (by decide +kernel) p13
private theorem p15 : G l23 l20 65537 := B 131071 (by decide) p7 p14
private theorem p16 : G l23 l20 32769 := W [3,7] (by decide +kernel) p15
private theorem p17 : G l22 l30 32769 := L (.W 65537 [3,7] (.B 131071 (.W 131073 [3] (.W 262145 [3,11,13,29] (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,13,83,97] .L) (.W 1048577 [3,13,83,97] .L))) (.W 524289 [3] (.W 1048577 [3,13,83,97] .L))))) (.W 131073 [3] (.W 262145 [3,13,29] (.B 524287 (.W 524289 [3] .L) (.W 524289 [3] .L)))))) (by decide +kernel)
private theorem p18 : G l22 l20 32769 := B 45841 (by decide) p16 p17
private theorem p19 : G l22 l20 16385 := W [7] (by decide +kernel) p18
private theorem p20 : G l21 l31 16385 := L (.W 32769 [7] (.B 45841 (.W 65537 [3] (.B 131071 (.W 131073 [11,17] (.W 262145 [3,11] (.B 366727 (.B 499711 (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,7,13,53] .L) (.W 1048577 [3,7,13,53] .L))) (.W 524289 [3] (.W 1048577 [3,7,13,53] .L))) (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,7,13] .L) (.W 1048577 [3,7,13] .L))) (.W 524289 [3] .L))) (.B 499711 (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,13,53] .L) (.W 1048577 [3,13,53] .L))) (.W 524289 [3] .L)) (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,13] .L) (.W 1048577 [3,13] .L))) (.W 524289 [3] .L)))))) (.W 131073 [11,17] (.W 262145 [3] (.B 366727 (.B 499711 (.B 524287 (.W 524289 [] .L) (.W 524289 [] .L)) (.B 524287 (.W 524289 [] .L) (.W 524289 [] .L))) (.B 499711 (.B 524287 (.W 524289 [] .L) (.W 524289 [] .L)) (.B 524287 (.W 524289 [] .L) (.W 524289 [] .L)))))))) (.W 65537 [3] (.B 131071 (.W 131073 [3,11] (.W 262145 [3,11,29] .L)) (.W 131073 [3,11] (.W 262145 [3,29] .L)))))) (by decide +kernel)
private theorem p21 : G l21 l20 16385 := B 31231 (by decide) p19 p20
private theorem p22 : G l8 l32 16385 := L (.B 31231 (.W 32769 [3,5,7] (.W 65537 [3,5,7] (.B 131071 (.W 131073 [3,31,277] (.B 149503 (.W 262145 [3,11,13] .L) (.W 262145 [3,11,13] .L))) (.W 131073 [3,31,277] (.B 149503 (.W 262145 [3,13] .L) (.W 262145 [3,13] .L)))))) (.W 32769 [3,5,7,107] (.W 65537 [3,5,7] (.B 131071 (.W 131073 [3,5,11,31,277] (.B 149503 (.W 262145 [3,11] .L) (.W 262145 [3,5,11] .L))) (.W 131073 [3,5,11,31,277] .L))))) (by decide +kernel)
private theorem p23 : G l8 l20 16385 := B 22921 (by decide) p21 p22
private theorem p24 : G l8 l20 8193 := W [3,5] (by decide +kernel) p23
private theorem p25 : G l8 l18 8193 := B 9343 (by decide) p6 p24
private theorem p26 : G l8 l18 4097 := W [3,37] (by decide +kernel) p25
private theorem p27 : G l8 l16 4097 := B 8191 (by decide) p5 p26
private theorem p28 : G l8 l14 4097 := B 5023 (by decide) p4 p27
private theorem p29 : G l8 l14 2049 := W [3,5] (by decide +kernel) p28
private theorem p30 : G l8 l14 1025 := W [3,5,23] (by decide +kernel) p29
private theorem p31 : G l8 l12 1025 := B 1951 (by decide) p3 p30
private theorem p32 : G l8 l12 513 := W [3,11] (by decide +kernel) p31
private theorem p33 : G l8 l12 257 := W [3,7] (by decide +kernel) p32
private theorem p34 : G l8 l10 257 := B 487 (by decide) p2 p33
private theorem p35 : G l8 l7 257 := B 313 (by decide) p1 p34
private theorem p36 : G l8 l7 129 := W [3,5] (by decide +kernel) p35
private theorem p37 : G l5 l33 129 := L (.W 257 [3,5] (.B 487 (.W 513 [3,7] (.B 631 (.W 1025 [3,7,11] (.W 2049 [3,13,23] (.W 4097 [3,5] (.B 8191 (.W 8193 [3,7] .L) (.W 8193 [3,7] .L))))) (.W 1025 [3,7,11] (.W 2049 [3,23] (.W 4097 [3,5,7] .L))))) (.W 513 [3,7] (.B 631 (.W 1025 [3,11] (.B 1951 (.W 2049 [3,13,23] (.W 4097 [3,5,47] .L)) (.W 2049 [3,13,23] (.W 4097 [3,5] .L)))) (.W 1025 [3,11] (.B 1951 (.W 2049 [3,23] .L) (.W 2049 [3,23] .L))))))) (by decide +kernel)
private theorem p38 : G l5 l7 129 := B 157 (by decide) p36 p37
private theorem p39 : G l5 l7 65 := W [11] (by decide +kernel) p38
private theorem p40 : G l5 l1 65 := B 127 (by decide) p0 p39
private theorem p41 : G l41 l34 8193 := L .U (by decide +kernel)
private theorem p42 : G l44 l42 8193 := L .U (by decide +kernel)
private theorem p43 : G l46 l45 16385 := L .U (by decide +kernel)
private theorem p44 : G l49 l47 65537 := L .U (by decide +kernel)
private theorem p45 : G l52 l50 131073 := L .U (by decide +kernel)
private theorem p46 : G l55 l53 524289 := L .U (by decide +kernel)
private theorem p47 : G l57 l56 524289 := L .U (by decide +kernel)
private theorem p48 : G l59 l58 1048577 := L .U (by decide +kernel)
private theorem p49 : G l61 l60 2097153 := L .U (by decide +kernel)
private theorem p50 : G l63 l62 2097153 := L .U (by decide +kernel)
private theorem p51 : G l65 l64 4194305 := L .U (by decide +kernel)
private theorem p52 : G l71 l66 268435457 := L (.B 536866807 (.W 536870913 [3,5,233] (.B 656146423 .U (.B 765935551 .U (.W 1073741825 [3,19,23,29] (.B 2147483647 (.W 2147483649 [3,17] (.W 4294967297 [3,5,7,29,9241,33601] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,7,17,19,59] (.W 34359738369 [3,31,33773] .L))))) (.W 2147483649 [3,17] (.W 4294967297 [3,5,7,29,33601] (.W 8589934593 [3,5,7] (.W 17179869185 [3,7,17,19,59] .L))))))))) (.W 536870913 [3,5,233] (.B 656146423 (.B 765935551 (.W 1073741825 [3,19,23] (.B 2147483647 .U (.W 2147483649 [3,5,7,17,61] (.W 4294967297 [3,7,33601] (.W 8589934593 [3,5,7,11,761,1613] (.W 17179869185 [3,7,17] (.B 24509937631 (.W 34359738369 [3,5,11,31,33773] (.B 39417020287 (.W 68719476737 [3,7,11] (.B 78834040573 (.W 137438953473 [3,5,7,223,9871] (.W 274877906945 [3,5,23,409] .L)) (.W 137438953473 [3,5,7,223,9871] (.W 274877906945 [3,5,23,409] .L)))) (.W 68719476737 [3,7,11] (.W 137438953473 [3,5,7,223,9871] .L)))) (.W 34359738369 [3,5,11,31,33773] (.B 39417020287 (.W 68719476737 [3,11] (.B 78834040573 (.W 137438953473 [3,5,7,23,223,9871] .L) (.W 137438953473 [3,5,7,23,223,9871] .L))) (.W 68719476737 [3,11] (.W 137438953473 [3,5,7,23,223,9871] .L))))))))))) (.W 1073741825 [3,19,23] (.B 2147483647 (.W 2147483649 [3,5,7,17] (.W 4294967297 [3,7,29,9241,33601] (.W 8589934593 [3,5,7,761,1613] (.W 17179869185 [3,5,7,17] (.W 34359738369 [3,5,11,31,33773] .L))))) (.W 2147483649 [3,5,7,17] (.W 4294967297 [3,7,29,33601] (.W 8589934593 [3,5,7,761,1613] (.W 17179869185 [3,7,17] .L))))))) (.B 765935551 (.W 1073741825 [3,19,23] (.B 2147483647 (.W 2147483649 [3,7,17,61] (.W 4294967297 [3,5,7,9241,33601] (.W 8589934593 [3,5,7,11,761] (.W 17179869185 [3,5,7,17,19] .L)))) (.W 2147483649 [3,7,17,61] (.W 4294967297 [3,5,7,33601] (.W 8589934593 [3,5,7,11,761] (.W 17179869185 [3,7,17,19] .L)))))) (.W 1073741825 [3,19,23] (.B 2147483647 (.W 2147483649 [3,7,17] (.W 4294967297 [3,5,7,29,9241,33601] (.W 8589934593 [3,5,7,761] .L))) (.W 2147483649 [3,7,17] (.W 4294967297 [3,5,7,29,33601] (.W 8589934593 [3,5,7,761] .L))))))))) (by decide +kernel)
private theorem p53 : G l70 l72 268435457 := L (.B 536866807 (.W 536870913 [3,5,233] (.B 656146423 (.B 765935551 (.W 1073741825 [3,11,19,29] (.B 2147483647 (.W 2147483649 [3,5,7,17,61] (.W 4294967297 [3,5,7,9241,33601] (.W 8589934593 [3,5,7,11,23,1613] (.B 9853052191 (.W 17179869185 [3,5,59] .L) (.W 17179869185 [3,5,7,59] .L))))) (.W 2147483649 [3,5,7,17,61] (.W 4294967297 [3,5,7,33601] (.W 8589934593 [3,5,7,11,23,1613] (.B 9853052191 (.W 17179869185 [3,59] .L) (.W 17179869185 [3,7,59] .L))))))) (.W 1073741825 [3,11,19,29] (.B 2147483647 (.W 2147483649 [3,5,7,17] (.W 4294967297 [3,5,7,29,9241,33601] (.W 8589934593 [3,5,7,23,1613] .L))) (.W 2147483649 [3,5,7,17] (.W 4294967297 [3,5,7,29,33601] (.W 8589934593 [3,5,7,23,1613] .L)))))) (.B 765935551 (.W 1073741825 [3,11,19,29] (.B 2147483647 (.W 2147483649 [3,7,17,61] (.W 4294967297 [3,5,7,9241,33601] (.W 8589934593 [3,5,7,11,23] .L))) (.W 2147483649 [3,7,17,61] (.W 4294967297 [3,5,7,33601] (.W 8589934593 [3,5,7,11,23] .L))))) (.W 1073741825 [3,11,19,29] (.B 2147483647 (.W 2147483649 [3,7,17] (.W 4294967297 [3,5,7,29,9241,33601] (.W 8589934593 [3,5,7,23] .L))) (.W 2147483649 [3,7,17] (.W 4294967297 [3,5,7,29,33601] .L))))))) (.W 536870913 [3,5,233] (.B 656146423 (.B 765935551 (.W 1073741825 [3,11,19] (.B 2147483647 (.W 2147483649 [3,5,7,17,61] (.W 4294967297 [3,7,9241,33601] (.W 8589934593 [3,5,7,11,23,761,1613] .L))) (.W 2147483649 [3,5,7,17,61] (.W 4294967297 [3,7,33601] (.W 8589934593 [3,5,7,11,23,761,1613] .L))))) (.W 1073741825 [3,11,19] (.B 2147483647 (.W 2147483649 [3,5,7,17] (.W 4294967297 [3,7,29,9241,33601] .L)) (.W 2147483649 [3,5,7,17] (.W 4294967297 [3,7,29,33601] .L))))) (.B 765935551 (.W 1073741825 [3,11,19] (.B 2147483647 (.W 2147483649 [3,7,17,61] (.W 4294967297 [3,5,7,9241,33601] .L)) (.W 2147483649 [3,7,17,61] (.W 4294967297 [3,5,7,33601] .L)))) (.W 1073741825 [3,11,19] (.B 2147483647 (.W 2147483649 [3,7,17] (.W 4294967297 [3,5,7,29,9241,33601] .L)) (.W 2147483649 [3,7,17] (.W 4294967297 [3,5,7,29,33601] .L)))))))) (by decide +kernel)
private theorem p54 : G l70 l66 268435457 := B 307945471 (by decide) p52 p53
private theorem p55 : G l70 l66 134217729 := W [3,5,7] (by decide +kernel) p54
private theorem p56 : G l70 l66 67108865 := W [3,7,19,31,163] (by decide +kernel) p55
private theorem p57 : G l74 l73 134217729 := L (.W 268435457 [3,7] (.B 307945471 (.B 536866807 (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3,23,29] (.B 1312132663 (.B 2147483647 (.W 2147483649 [3,17,61] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,17,61] (.W 4294967297 [3,5,7] .L))) (.B 2147483647 (.W 2147483649 [3,17,61] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,17,61] (.W 4294967297 [3,5,7] .L))))) (.W 1073741825 [3,23,29] (.B 1312132663 (.B 2147483647 (.W 2147483649 [3,17] (.W 4294967297 [3,5,7,29,9241] .L)) (.W 2147483649 [3,17] (.W 4294967297 [3,5,7,29] .L))) (.B 2147483647 (.W 2147483649 [3,17] (.W 4294967297 [3,5,7,29,9241] .L)) (.W 2147483649 [3,17] .L)))))) (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3,23] (.B 1312132663 (.B 2147483647 (.W 2147483649 [3,7,17,61] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,7,17,61] .L)) (.B 2147483647 (.W 2147483649 [3,7,17,61] (.W 4294967297 [3,7,9241] .L)) (.W 2147483649 [3,7,17,61] .L)))) (.W 1073741825 [3,23] (.B 1312132663 (.B 2147483647 (.W 2147483649 [3,7,17] .L) (.W 2147483649 [3,7,17] .L)) (.B 2147483647 (.W 2147483649 [3,7,17] .L) (.W 2147483649 [3,7,17] .L))))))) (.B 536866807 (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3,29] (.B 1312132663 (.B 2147483647 (.W 2147483649 [3,7,17,61] .L) (.W 2147483649 [3,7,17,61] .L)) (.B 2147483647 (.W 2147483649 [3,7,17,61] .L) (.W 2147483649 [3,7,17,61] .L)))) (.W 1073741825 [3,29] (.B 1312132663 (.B 2147483647 (.W 2147483649 [3,7,17] .L) (.W 2147483649 [3,7,17] .L)) (.B 2147483647 (.W 2147483649 [3,7,17] .L) (.W 2147483649 [3,7,17] .L)))))) (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3] (.B 1312132663 (.B 2147483647 (.W 2147483649 [7,17,61] .L) (.W 2147483649 [7,17,61] .L)) (.B 2147483647 (.W 2147483649 [7,17,61] .L) (.W 2147483649 [7,17,61] .L)))) (.W 1073741825 [3] (.B 1312132663 (.B 2147483647 (.W 2147483649 [3,7,17] .L) (.W 2147483649 [3,7,17] .L)) (.B 2147483647 (.W 2147483649 [3,7,17] .L) (.W 2147483649 [3,7,17] .L))))))))) (by decide +kernel)
private theorem p58 : G l69 l75 134217729 := L (.W 268435457 [3,5,7] (.B 307945471 (.B 536866807 (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3,5,19,23,29] (.B 2147483647 (.W 2147483649 [3,7,17,61] .L) (.W 2147483649 [3,7,17,61] .L))) (.W 1073741825 [3,5,19,23,29] (.B 2147483647 (.W 2147483649 [3,7,17] .L) (.W 2147483649 [3,7,17] .L))))) (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3,5,19,23] (.B 2147483647 (.W 2147483649 [3,7,17,61] .L) (.W 2147483649 [3,7,17,61] .L))) (.W 1073741825 [3,5,19,23] .L)))) (.B 536866807 (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3,5,11,19,29] .L) (.W 1073741825 [3,5,11,19,29] .L))) (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3,5,11,19] .L) (.W 1073741825 [3,5,11,19] .L)))))) (by decide +kernel)
private theorem p59 : G l69 l73 134217729 := B 164016583 (by decide) p57 p58
private theorem p60 : G l69 l73 67108865 := W [3,7,19,31,163] (by decide +kernel) p59
private theorem p61 : G l69 l66 67108865 := B 82018303 (by decide) p56 p60
private theorem p62 : G l69 l66 33554433 := W [3,5,11,251] (by decide +kernel) p61
private theorem p63 : G l68 l76 33554433 := L (.W 67108865 [3,5,11,251] (.B 82018303 (.W 134217729 [3,7,19,163] (.W 268435457 [3,5,7,11] (.B 307945471 (.W 536870913 [3,5,233] (.B 656146423 (.B 765935551 (.W 1073741825 [3,19,23,8941] .L) (.W 1073741825 [3,19,23,8941] .L)) (.B 765935551 (.W 1073741825 [3,19,23,8941] .L) (.W 1073741825 [3,19,23,8941] .L)))) (.W 536870913 [3,5,233] (.B 656146423 (.B 765935551 (.W 1073741825 [3,11,19,8941] .L) (.W 1073741825 [3,11,19,8941] .L)) (.B 765935551 (.W 1073741825 [3,11,19,8941] .L) (.W 1073741825 [3,11,19,8941] .L))))))) (.W 134217729 [3,7,19,163] (.B 164016583 (.W 268435457 [3,7,11] (.B 307945471 (.W 536870913 [3,5,233] (.B 765935551 (.W 1073741825 [3,23,8941] .L) (.W 1073741825 [3,23,8941] .L))) (.W 536870913 [3,5,233] .L))) (.W 268435457 [3,5,7,11] (.B 307945471 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L))))))) (by decide +kernel)
private theorem p64 : G l68 l66 33554433 := B 67108351 (by decide) p62 p63
private theorem p65 : G l68 l66 16777217 := W [3,5,7,31] (by decide +kernel) p64
private theorem p66 : G l68 l66 8388609 := W [3,71,1531] (by decide +kernel) p65
private theorem p67 : G l67 l77 8388609 := L (.W 16777217 [3,71,1531] (.W 33554433 [3,5,7,31] (.B 67108351 (.W 67108865 [3,5,11,251] (.B 82018303 (.W 134217729 [3,7,31,163] (.W 268435457 [3,5,7] .L)) (.W 134217729 [3,7,31,163] (.B 164016583 (.W 268435457 [3,7] .L) (.W 268435457 [3,5,7] .L))))) (.W 67108865 [3,5,11,251] (.B 82018303 (.W 134217729 [3,7,163] (.W 268435457 [3,5,7,11] .L)) (.W 134217729 [3,7,163] (.B 164016583 (.W 268435457 [3,7,11] .L) (.W 268435457 [3,5,7,11] .L)))))))) (by decide +kernel)
private theorem p68 : G l67 l66 8388609 := B 16777183 (by decide) p66 p67
private theorem p69 : G l82 l78 67108865 := L (.W 134217729 [3,5,7,19,31] (.B 230959087 (.W 268435457 [3,5,7] (.B 461918173 (.B 536866807 (.W 536870913 [3,5,7,233] (.B 656146423 (.W 1073741825 [3,5,7,19,29] (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L))) (.W 1073741825 [3,5,7,19,29] (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L))))) (.W 536870913 [3,5,7,233] (.B 656146423 (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,5,7,17] .L) (.W 2147483649 [3,5,7,17] .L))) (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,5,7,17] .L) (.W 2147483649 [3,5,7,17] .L)))))) (.B 536866807 (.W 536870913 [3,5,7,233] (.B 656146423 (.W 1073741825 [3,7,19,29] (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L))) (.W 1073741825 [3,7,19,29] (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L))))) (.W 536870913 [3,5,7,233] (.B 656146423 (.W 1073741825 [3,7,19] (.B 2147483647 (.W 2147483649 [3,5,7,17] .L) (.W 2147483649 [3,5,7,17] .L))) (.W 1073741825 [3,7,19] .L)))))) (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,7,233] (.B 656146423 (.B 923836351 (.W 1073741825 [3,7,19,29] .L) (.W 1073741825 [3,7,19,29] .L)) (.B 923836351 (.W 1073741825 [3,7,19,29] .L) (.W 1073741825 [3,7,19,29] .L)))) (.W 536870913 [3,5,7,233] (.B 656146423 (.B 923836351 (.W 1073741825 [3,7,19] .L) (.W 1073741825 [3,7,19] .L)) (.B 923836351 (.W 1073741825 [3,7,19] .L) (.W 1073741825 [3,7,19] .L)))))))) (by decide +kernel)
private theorem p70 : G l81 l83 67108865 := L (.W 134217729 [3,5,7,19,31] (.B 164016583 (.B 230959087 (.W 268435457 [3] (.B 461918173 (.B 536866807 (.W 536870913 [5,7,233] (.W 1073741825 [3,5,29] .L)) (.W 536870913 [5,7,233] (.W 1073741825 [3,5] .L))) (.B 536866807 (.W 536870913 [5,7,233] (.W 1073741825 [3,29] .L)) (.W 536870913 [5,7,233] (.W 1073741825 [3] .L))))) (.W 268435457 [3] (.B 536866807 (.W 536870913 [3,5,7,233] (.B 923836351 (.W 1073741825 [3,29] .L) (.W 1073741825 [3,29] .L))) (.W 536870913 [3,5,7,233] .L)))) (.B 230959087 (.W 268435457 [3,5,7] (.B 312033991 (.B 461918173 (.B 536866807 (.W 536870913 [3,5,233] (.W 1073741825 [3,5,19,29,277] .L)) (.W 536870913 [3,5,233] (.W 1073741825 [3,5,19,277] .L))) (.B 536866807 (.W 536870913 [3,5,233] (.W 1073741825 [3,19,29,277] .L)) (.W 536870913 [3,5,233] (.W 1073741825 [3,19,277] .L)))) (.B 461918173 (.B 536866807 (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19,29] .L)) (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19] .L))) (.B 536866807 (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19,29] .L)) (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19] .L)))))) (.W 268435457 [3,5,7] (.B 312033991 (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)) (.B 536866807 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L))))))) (by decide +kernel)
private theorem p71 : G l81 l78 67108865 := B 82018303 (by decide) p69 p70
private theorem p72 : G l81 l78 33554433 := W [3,5,11,239] (by decide +kernel) p71
private theorem p73 : G l80 l84 33554433 := L (.W 67108865 [3,5,11,239] (.B 82018303 (.W 134217729 [3,5,7,19] (.B 230959087 (.W 268435457 [3,5,7,11] (.B 461918173 (.W 536870913 [3,5,7,233] (.B 656146423 (.W 1073741825 [3,5,7,19,8941] .L) (.W 1073741825 [3,5,7,19,8941] .L))) (.W 536870913 [3,5,7,233] .L))) (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,233] .L)))) (.W 134217729 [3,5,7,19] (.B 164016583 (.B 230959087 (.W 268435457 [3,11] (.B 461918173 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L))) (.W 268435457 [3,11] (.W 536870913 [3,5,7,233] .L))) (.B 230959087 (.W 268435457 [3,5,7,11] (.B 312033991 (.B 461918173 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)) (.B 461918173 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L)))) (.W 268435457 [3,5,7,11] (.B 312033991 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,7,233] .L)))))))) (by decide +kernel)
private theorem p74 : G l80 l78 33554433 := B 67108351 (by decide) p72 p73
private theorem p75 : G l80 l78 16777217 := W [3,5,31,139] (by decide +kernel) p74
private theorem p76 : G l80 l78 8388609 := W [3,71,1531] (by decide +kernel) p75
private theorem p77 : G l79 l85 8388609 := L (.W 16777217 [3,71,1531] (.W 33554433 [3,5,31,139] (.B 67108351 (.W 67108865 [3,5,11,239] (.B 82018303 (.W 134217729 [3,5,7,31] (.B 230959087 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L))) (.W 134217729 [3,5,7,31] (.B 164016583 (.B 230959087 (.W 268435457 [3,7] .L) (.W 268435457 [3,7] .L)) (.B 230959087 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L)))))) (.W 67108865 [3,5,11,239] (.B 82018303 (.W 134217729 [3,5,7] (.B 230959087 (.W 268435457 [3,5,7,11] .L) (.W 268435457 [3,5,7,11] .L))) (.W 134217729 [3,5,7] (.B 164016583 (.B 230959087 (.W 268435457 [3,7,11] .L) (.W 268435457 [3,7,11] .L)) (.B 230959087 (.W 268435457 [3,5,7,11] .L) (.W 268435457 [3,5,7,11] .L))))))))) (by decide +kernel)
private theorem p78 : G l79 l78 8388609 := B 16777183 (by decide) p76 p77
private theorem p79 : G l87 l86 8388609 := L (.B 16777183 (.W 16777217 [3,71,1531] (.W 33554433 [3,5,7,31,139] (.B 61513723 (.B 67108351 (.W 67108865 [3,11] (.W 134217729 [3,5,7,19,31,163] (.W 268435457 [3,5,7] (.B 307945471 (.B 536866807 (.W 536870913 [3,5,7,11,233] (.W 1073741825 [3,7,19,23,29] .L)) (.W 536870913 [3,5,7,11,233] (.W 1073741825 [3,7,19,23] .L))) (.B 536866807 (.W 536870913 [3,5,7,11,233] (.W 1073741825 [3,7,11,19,29] .L)) (.W 536870913 [3,5,7,11,233] (.W 1073741825 [3,7,11,19] .L))))))) (.W 67108865 [3,11] (.W 134217729 [3,5,7,19,163] (.W 268435457 [3,5,7,11] (.B 307945471 (.W 536870913 [3,5,7,11,233] .L) (.W 536870913 [3,5,7,11,233] .L)))))) (.B 67108351 (.W 67108865 [3,11] (.W 134217729 [3,5,7,19,31,163] (.W 268435457 [3,5,7] (.B 307945471 (.B 536866807 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L)) (.B 536866807 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L)))))) (.W 67108865 [3,11] (.W 134217729 [3,5,7,19,163] (.W 268435457 [3,5,7,11] (.B 307945471 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L))))))))) (.W 16777217 [3,71,1531] (.W 33554433 [3,7,31,139] (.B 61513723 (.B 67108351 (.W 67108865 [3,5,11] (.W 134217729 [3,5,7,31,163] (.W 268435457 [3,5,7] .L))) (.W 67108865 [3,5,11] (.W 134217729 [3,5,7,163] (.W 268435457 [3,5,7,11] .L)))) (.B 67108351 (.W 67108865 [3,5,11] (.W 134217729 [3,5,7,31,163] (.W 268435457 [3,5,7] .L))) (.W 67108865 [3,5,11] (.W 134217729 [3,5,7,163] (.W 268435457 [3,5,7,11] .L)))))))) (by decide +kernel)
private theorem p80 : G l89 l88 8388609 := L (.W 16777217 [3,5,11,71,1531] (.B 23935487 (.W 33554433 [3,5,7,31] (.B 67108351 (.W 67108865 [3,5,11] (.B 82018303 (.W 134217729 [3,7,19,31,163] (.W 268435457 [3,5,7] (.B 307945471 (.B 382967791 (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)) (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L))) (.B 382967791 (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)) (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)))))) (.W 134217729 [3,7,19,31,163] (.B 164016583 (.W 268435457 [3] .L) (.W 268435457 [3,5,7] .L))))) (.W 67108865 [3,5,11] (.B 82018303 (.W 134217729 [3,7,19,163] (.W 268435457 [3,5,7,11] .L)) (.W 134217729 [3,7,19,163] (.B 164016583 (.W 268435457 [3,11] .L) (.W 268435457 [3,5,7,11] .L))))))) (.W 33554433 [3,5,7,19,31,139,233,269,499,787] (.B 67108351 (.W 67108865 [3,5,11,1201,7669] (.B 82018303 (.B 100663097 (.W 134217729 [3,5,7,31,163] (.W 268435457 [3,5,7] .L)) (.W 134217729 [3,5,7,11,19,31,43,163,6761] (.W 268435457 [3,5,7,13,29,1223] .L))) (.B 100663097 (.W 134217729 [3,5,7,31,163] (.B 164016583 (.W 268435457 [3] .L) (.W 268435457 [3,5,7] .L))) (.W 134217729 [3,5,7,11,19,31,43,137,163,6761] (.B 164016583 (.W 268435457 [3,5,13,29,1223] .L) (.W 268435457 [3,5,7,13,29,83,1223] .L)))))) (.W 67108865 [3,5,11,97,1201,7669] (.B 82018303 (.B 100663097 (.W 134217729 [3,5,7,163] (.W 268435457 [3,5,7,11] .L)) (.W 134217729 [3,5,7,11,19,43,163,6761] (.W 268435457 [3,5,7,11,13,29,1223] .L))) (.B 100663097 (.W 134217729 [3,5,7,163] (.B 164016583 (.W 268435457 [3,11] .L) (.W 268435457 [3,5,7,11] .L))) (.W 134217729 [3,5,7,11,19,43,137,163,6761] (.B 164016583 (.W 268435457 [3,5,11,13,29,1223] .L) (.W 268435457 [3,5,7,11,13,29,83,1223] .L)))))))))) (by decide +kernel)
private theorem p81 : G l54 l90 8388609 := L (.W 16777217 [3,5,11,47,71,1531] (.B 23935487 (.W 33554433 [3,5,7,31] (.B 67108351 (.W 67108865 [3,5,11] (.B 82018303 (.W 134217729 [3,7,31,163] (.W 268435457 [3,5,7] .L)) (.W 134217729 [3,7,31,163] .L))) (.W 67108865 [3,5,11] (.B 82018303 (.W 134217729 [3,7,163] .L) (.W 134217729 [3,7,163] .L))))) (.W 33554433 [3,5,7,19,31,139,233,269,499,787] (.B 67108351 (.W 67108865 [3,5,11,19,1201,7669] (.B 82018303 (.W 134217729 [3,5,7,11,17,31,43,163,6761] .L) (.W 134217729 [3,5,7,11,17,31,43,137,163,6761] .L))) (.W 67108865 [3,5,11,19,97,1201,7669] (.B 82018303 (.W 134217729 [3,5,7,11,17,43,163,6761] .L) (.W 134217729 [3,5,7,11,17,43,137,163,6761] .L))))))) (by decide +kernel)
private theorem p82 : G l54 l88 8388609 := B 16777183 (by decide) p80 p81
private theorem p83 : G l54 l86 8388609 := B 15378431 (by decide) p79 p82
private theorem p84 : G l54 l78 8388609 := B 14434943 (by decide) p78 p83
private theorem p85 : G l54 l66 8388609 := B 11967743 (by decide) p68 p84
private theorem p86 : G l54 l66 4194305 := W [3,5,11,13,23,47,107,1609,1873] (by decide +kernel) p85
private theorem p87 : G l54 l64 4194305 := B 4811647 (by decide) p51 p86
private theorem p88 : G l54 l64 2097153 := W [3,5,7,11,13,61] (by decide +kernel) p87
private theorem p89 : G l54 l62 2097153 := B 4194271 (by decide) p50 p88
private theorem p90 : G l54 l60 2097153 := B 3145721 (by decide) p49 p89
private theorem p91 : G l54 l60 1048577 := W [3,5,7,11,23,71,211,241,659] (by decide +kernel) p90
private theorem p92 : G l54 l58 1048577 := B 1994623 (by decide) p48 p91
private theorem p93 : G l54 l58 524289 := W [3,13] (by decide +kernel) p92
private theorem p94 : G l54 l56 524289 := B 1048573 (by decide) p47 p93
private theorem p95 : G l54 l53 524289 := B 1048447 (by decide) p46 p94
private theorem p96 : G l54 l53 262145 := W [3,5,7] (by decide +kernel) p95
private theorem p97 : G l95 l91 2097153 := L .U (by decide +kernel)
private theorem p98 : G l97 l96 4194305 := L .U (by decide +kernel)
private theorem p99 : G l99 l98 8388609 := L (.W 16777217 [3,7,71] (.W 33554433 [3,5,7,31] (.B 67108351 (.W 67108865 [3,5,61] (.B 82018303 (.W 134217729 [3,7,31,163] (.B 255311743 (.W 268435457 [3,5,13] (.B 307945471 (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)) (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)))) (.W 268435457 [3,5,13] (.B 307945471 (.B 536866807 (.W 536870913 [3,233] .L) (.W 536870913 [3,233] .L)) (.B 536866807 (.W 536870913 [3,233] .L) (.W 536870913 [3,233] .L)))))) (.W 134217729 [3,7,31,163] (.B 255311743 (.W 268435457 [3,5,13] .L) (.W 268435457 [3,5,13] .L))))) (.W 67108865 [3,5,61] (.B 82018303 (.W 134217729 [3,7,163] (.B 255311743 (.W 268435457 [3,5,11,13] .L) (.W 268435457 [3,5,11,13] .L))) (.W 134217729 [3,7,163] (.B 255311743 (.W 268435457 [3,5,11,13] .L) (.W 268435457 [3,5,11,13] .L)))))))) (by decide +kernel)
private theorem p100 : G l101 l100 8388609 := L (.W 16777217 [3,7,71] (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,239] (.B 82018303 (.W 134217729 [3,7,31] (.B 230959087 (.B 255311743 (.W 268435457 [3,5,13] (.B 461918173 (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)) (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L)))) (.W 268435457 [3,5,13] (.B 461918173 (.B 536866807 (.W 536870913 [3,233] .L) (.W 536870913 [3,233] .L)) (.B 536866807 (.W 536870913 [3,233] .L) (.W 536870913 [3,233] .L))))) (.B 255311743 (.W 268435457 [3,5,13] (.B 536866807 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,233] .L))) (.W 268435457 [3,5,13] .L)))) (.W 134217729 [3,7,31] (.B 230959087 (.B 255311743 (.W 268435457 [3,13] .L) (.W 268435457 [3,13] .L)) (.B 255311743 (.W 268435457 [3,13] .L) (.W 268435457 [3,13] .L)))))) (.W 67108865 [3,5,239] (.B 82018303 (.W 134217729 [3,7] (.B 230959087 (.B 255311743 (.W 268435457 [3,5,11,13] .L) (.W 268435457 [3,5,11,13] .L)) (.B 255311743 (.W 268435457 [3,5,11,13] .L) (.W 268435457 [3,5,11,13] .L)))) (.W 134217729 [3,7] (.B 230959087 (.B 255311743 (.W 268435457 [3,11,13] .L) (.W 268435457 [3,11,13] .L)) (.B 255311743 (.W 268435457 [3,11,13] .L) (.W 268435457 [3,11,13] .L))))))))) (by decide +kernel)
private theorem p101 : G l94 l102 8388609 := L (.B 15378431 (.W 16777217 [3,7,71] (.W 33554433 [3,7,31] (.B 61513723 (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,31,163] (.B 255311743 (.W 268435457 [3,13] (.B 307945471 (.B 536866807 (.W 536870913 [3,5,11,233] .L) (.W 536870913 [3,5,11,233] .L)) (.B 536866807 (.W 536870913 [3,5,11,233] .L) (.W 536870913 [3,5,11,233] .L)))) (.W 268435457 [3,13] .L)))) (.W 67108865 [3,5] (.W 134217729 [3,5,7,163] (.B 255311743 (.W 268435457 [3,11,13] .L) (.W 268435457 [3,11,13] .L))))) (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,7,31,163] (.B 255311743 (.W 268435457 [3,5,13] .L) (.W 268435457 [3,5,13] .L)))) (.W 67108865 [3,5] (.W 134217729 [3,7,163] (.B 255311743 (.W 268435457 [3,5,11,13] .L) (.W 268435457 [3,5,11,13] .L)))))))) (.W 16777217 [3,5,7,11,59,71] (.W 33554433 [3,5,7,19,31,233,269,499] (.B 67108351 (.W 67108865 [3,5,11,13,137,7669] (.B 82018303 (.W 134217729 [3,5,7,11,17,31,37,163] .L) (.W 134217729 [3,5,7,11,17,31,37,163] .L))) (.W 67108865 [3,5,11,13,97,137,7669] (.B 82018303 (.W 134217729 [3,5,7,11,17,37,163] .L) (.W 134217729 [3,5,7,11,17,37,163] .L))))))) (by decide +kernel)
private theorem p102 : G l94 l100 8388609 := B 14434943 (by decide) p100 p101
private theorem p103 : G l94 l98 8388609 := B 12581357 (by decide) p99 p102
private theorem p104 : G l94 l98 4194305 := W [3,5,11,47,107,1873] (by decide +kernel) p103
private theorem p105 : G l94 l96 4194305 := B 4811647 (by decide) p98 p104
private theorem p106 : G l94 l96 2097153 := W [3,5,11,13] (by decide +kernel) p105
private theorem p107 : G l94 l91 2097153 := B 4194271 (by decide) p97 p106
private theorem p108 : G l94 l91 1048577 := W [3,5,7,71,211,241,659] (by decide +kernel) p107
private theorem p109 : G l105 l103 4194305 := L (.B 6290681 (.W 8388609 [3,7,11,47] (.W 16777217 [3,7,37] (.B 33554167 .U (.W 33554433 [3,5,31,227] (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,5,7,229] (.B 255311743 (.W 268435457 [3,5,3701] (.W 536870913 [3,5,7,71,233] (.B 656146423 (.W 1073741825 [3,5] (.B 2147483647 (.W 2147483649 [3,5,7,31] (.W 4294967297 [3,7,9241] .L)) (.W 2147483649 [3,5,7,31] (.W 4294967297 [3,7] .L)))) (.W 1073741825 [3,5] (.B 2147483647 (.W 2147483649 [3,5,7,31] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,5,7,31] .L)))))) (.W 268435457 [3,5,3701] (.W 536870913 [3,7,71,233] (.B 656146423 (.W 1073741825 [3,5] (.B 2147483647 (.W 2147483649 [3,5,31] .L) (.W 2147483649 [3,5,31] .L))) (.W 1073741825 [3,5] (.B 2147483647 (.W 2147483649 [3,5,31] .L) (.W 2147483649 [3,5,31] .L)))))))) (.W 134217729 [3,5,7,229] (.B 255311743 (.W 268435457 [3,3701] (.W 536870913 [3,5,7,71,233] (.W 1073741825 [3,5] .L))) (.W 268435457 [3,3701] (.W 536870913 [3,5,7,71,233] (.W 1073741825 [3,5] .L))))))))))) (.W 8388609 [3,5,7,11,47] (.B 15378431 (.W 16777217 [3,7,37] (.B 33554167 (.W 33554433 [3,29,31] (.B 61513723 (.W 67108865 [3,5,17] (.W 134217729 [3,5,7] (.B 255311743 (.W 268435457 [3,5,3701] .L) (.W 268435457 [3,5,3701] .L)))) (.W 67108865 [3,5,17] (.W 134217729 [3,5,7] (.B 255311743 (.W 268435457 [3,5,3701] .L) (.W 268435457 [3,5,3701] .L)))))) (.W 33554433 [3,29,31] (.B 61513723 (.W 67108865 [3,5] (.W 134217729 [3,5,7,229] (.B 255311743 (.W 268435457 [3,3701] .L) (.W 268435457 [3,3701] .L)))) (.W 67108865 [3,5] (.W 134217729 [3,5,7,229] .L)))))) (.W 16777217 [3,7,11,19,37,59] (.B 28869881 (.B 33554167 (.W 33554433 [3,5,29,31] (.W 67108865 [3,5,17] (.B 82018303 (.W 134217729 [3,5,7,179] .L) (.W 134217729 [3,5,7,179] .L)))) (.W 33554433 [3,5,29,31] (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,5,7,179,229] .L) (.W 134217729 [3,5,7,179,229] .L))))) (.B 33554167 (.W 33554433 [3,5,19,29,31,113,499] (.W 67108865 [3,5,11,17,31,137,7669] (.B 82018303 (.W 134217729 [3,5,7,23,37,17291] .L) (.W 134217729 [3,5,7,23,37,17291] .L)))) (.W 33554433 [3,5,19,29,31,113,499] (.W 67108865 [3,5,11,31,137,2707,7669] (.B 82018303 (.W 134217729 [3,5,7,23,37,41,229,17291] .L) (.W 134217729 [3,5,7,23,37,41,229,17291] .L)))))))))) (by decide +kernel)
private theorem p110 : G l104 l106 4194305 := L (.B 6290681 (.W 8388609 [3,7,11,47] (.W 16777217 [3,7] (.B 33554167 (.W 33554433 [3,5,7,31,227] (.W 67108865 [3,5,17] (.B 82018303 (.W 134217729 [3,5,7,163] .L) (.W 134217729 [3,5,7,163] .L)))) (.W 33554433 [3,5,7,31,227] (.W 67108865 [3,5] .L))))) (.W 8388609 [3,5,7,11,47,107] (.B 14434943 (.W 16777217 [3,7] (.B 33554167 (.W 33554433 [3,5,29,31] (.W 67108865 [3,5,17,239] .L)) (.W 33554433 [3,5,29,31] (.W 67108865 [3,5,239] .L)))) (.B 15378431 (.W 16777217 [3,7] (.B 33554167 (.W 33554433 [3,7,29,31] (.B 61513723 (.W 67108865 [3,5,17] .L) (.W 67108865 [3,5,17] .L))) (.W 33554433 [3,7,29,31] (.B 61513723 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))))) (.W 16777217 [3,7,11,19,59] (.B 33554167 (.W 33554433 [3,5,7,19,29,31,113,269,499] (.W 67108865 [3,5,11,17,137,7669] .L)) (.W 33554433 [3,5,7,19,29,31,113,269,499] (.W 67108865 [3,5,11,137,2707,7669] .L)))))))) (by decide +kernel)
private theorem p111 : G l104 l103 4194305 := B 4811647 (by decide) p109 p110
private theorem p112 : G l104 l103 2097153 := W [3,5,13] (by decide +kernel) p111
private theorem p113 : G l93 l107 2097153 := L (.W 4194305 [3,5,11,13] (.B 4811647 (.B 6290681 (.W 8388609 [3,11,47] (.W 16777217 [3,7,37,71] (.W 33554433 [3,5,31,227] (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))))) (.W 8388609 [3,5,11,47,1873] (.B 15378431 (.W 16777217 [3,7,37,71] (.W 33554433 [3,29,31] (.B 61513723 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))))) (.W 16777217 [3,5,7,11,19,37,59,71] (.B 28869881 (.W 33554433 [3,5,29,31] (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))) (.W 33554433 [3,5,19,29,31,113,233,499] (.B 67108351 (.W 67108865 [3,5,11,31,137,7669] .L) (.W 67108865 [3,5,11,31,97,137,7669] .L)))))))) (.B 6290681 (.W 8388609 [3,11,47] (.W 16777217 [3,7,71] (.W 33554433 [3,5,7,31,227] .L))) (.W 8388609 [3,5,11,47,107,1873] (.B 14434943 (.W 16777217 [3,7,71] (.W 33554433 [3,5,29,31] .L)) (.B 15378431 (.W 16777217 [3,7,71] (.W 33554433 [3,7,29,31] .L)) (.W 16777217 [3,5,7,11,19,59,71] (.W 33554433 [3,5,7,19,29,31,113,233,269,499] .L)))))))) (by decide +kernel)
private theorem p114 : G l93 l103 2097153 := B 4194271 (by decide) p112 p113
private theorem p115 : G l93 l103 1048577 := W [3,5,7,71,211,241,659] (by decide +kernel) p114
private theorem p116 : G l93 l91 1048577 := B 2096893 (by decide) p108 p115
private theorem p117 : G l111 l108 4194305 := L (.W 8388609 [3,5,7,11,47,1609] (.B 11967743 (.W 16777217 [3,7,37] (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,5,17,251] (.B 82018303 (.W 134217729 [3,7] (.W 268435457 [3,5,7,13,3701] .L)) (.W 134217729 [3,7] (.W 268435457 [3,5,7,13,3701] .L))))) (.W 33554433 [3,5,31] (.W 67108865 [3,5,251] (.B 82018303 (.W 134217729 [3,7,229] .L) (.W 134217729 [3,7,229] .L)))))) (.B 12581357 (.W 16777217 [3,37] (.B 33554167 (.W 33554433 [3,5,31,139] (.W 67108865 [3,5,17,61] (.B 82018303 (.W 134217729 [3,5,7] (.W 268435457 [3,5,13,3701] .L)) (.W 134217729 [3,5,7] (.W 268435457 [3,5,13,3701] .L))))) (.W 33554433 [3,5,31,139] (.W 67108865 [3,5,61] (.B 82018303 (.W 134217729 [3,5,7,229] .L) (.W 134217729 [3,5,7,229] .L)))))) (.B 15378431 (.W 16777217 [3,7,37] (.B 33554167 (.W 33554433 [3,31,139] (.B 61513723 (.W 67108865 [3,5,17] (.W 134217729 [3,5,7] (.W 268435457 [3,5,13,3701] .L))) (.W 67108865 [3,5,17] (.W 134217729 [3,5,7] .L)))) (.W 33554433 [3,31,139] (.B 61513723 (.W 67108865 [3,5] (.W 134217729 [3,5,7,229] .L)) (.W 67108865 [3,5] (.W 134217729 [3,5,7,229] .L)))))) (.W 16777217 [3,7,11,37] (.B 23935487 (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,5,17] (.B 82018303 (.W 134217729 [3,7] .L) (.W 134217729 [3,7] .L)))) (.W 33554433 [3,5,31] (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,7,229] .L) (.W 134217729 [3,7,229] .L))))) (.B 28869881 (.B 33554167 (.W 33554433 [3,5,31,139] (.W 67108865 [3,5,17] (.B 82018303 (.W 134217729 [3,5,7,179] .L) (.W 134217729 [3,5,7,179] .L)))) (.W 33554433 [3,5,31,139] (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,5,7,179,229] .L) (.W 134217729 [3,5,7,179,229] .L))))) (.B 33554167 (.W 33554433 [3,5,19,31,139,499] (.W 67108865 [3,5,11,13,17,31,7669] (.B 82018303 (.W 134217729 [3,5,7,17,23,43] .L) (.W 134217729 [3,5,7,17,23,43] .L)))) (.W 33554433 [3,5,19,31,139,499] (.W 67108865 [3,5,11,13,31,2707,7669] (.B 82018303 (.W 134217729 [3,5,7,17,23,41,43,229] .L) (.W 134217729 [3,5,7,17,23,41,43,229] .L)))))))))))) (by decide +kernel)
private theorem p118 : G l110 l112 4194305 := L (.W 8388609 [3,5,7,11,47,107,1609] (.B 11967743 (.W 16777217 [3,7] (.B 33554167 (.W 33554433 [3,5,7,31] (.W 67108865 [3,5,17,251] .L)) (.W 33554433 [3,5,7,31] (.W 67108865 [3,5,251] .L)))) (.B 12581357 (.W 16777217 [3] (.B 33554167 (.W 33554433 [3,5,7,31,139] (.W 67108865 [3,17,61] .L)) (.W 33554433 [3,5,7,31,139] (.W 67108865 [3,61] .L)))) (.B 14434943 (.W 16777217 [3,7] (.B 33554167 (.W 33554433 [3,5,31,139] (.W 67108865 [3,5,17,239] .L)) (.W 33554433 [3,5,31,139] (.W 67108865 [3,5,239] .L)))) (.B 15378431 (.W 16777217 [3,7] (.B 33554167 (.W 33554433 [3,7,31,139] (.B 61513723 (.W 67108865 [3,5,17] .L) (.W 67108865 [3,5,17] .L))) (.W 33554433 [3,7,31,139] (.B 61513723 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))))) (.W 16777217 [3,7,11] (.B 23935487 (.B 33554167 (.W 33554433 [3,5,7,31] (.W 67108865 [3,5,17] .L)) (.W 33554433 [3,5,7,31] (.W 67108865 [3,5] .L))) (.B 33554167 (.W 33554433 [3,5,7,19,31,139,269,499] (.W 67108865 [3,5,11,13,17,7669] .L)) (.W 33554433 [3,5,7,19,31,139,269,499] (.W 67108865 [3,5,11,13,2707,7669] .L)))))))))) (by decide +kernel)
private theorem p119 : G l110 l108 4194305 := B 4811647 (by decide) p117 p118
private theorem p120 : G l110 l108 2097153 := W [3,5,13] (by decide +kernel) p119
private theorem p121 : G l109 l113 2097153 := L (.W 4194305 [3,5,11,13] (.B 4811647 (.W 8388609 [3,5,11,47,1609,1873] (.B 11967743 (.W 16777217 [3,7,37,71] (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,251] .L) (.W 67108865 [3,5,251] .L)))) (.B 12581357 (.W 16777217 [3,37,71] (.W 33554433 [3,5,31,139] (.B 67108351 (.W 67108865 [3,5,61] .L) (.W 67108865 [3,5,61] .L)))) (.B 15378431 (.W 16777217 [3,7,37,71] (.W 33554433 [3,31,139] (.B 61513723 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))))) (.W 16777217 [3,5,7,11,37,71] (.B 23935487 (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))) (.B 28869881 (.W 33554433 [3,5,31,139] (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))) (.W 33554433 [3,5,19,31,139,233,499] (.B 67108351 (.W 67108865 [3,5,11,13,31,7669] .L) (.W 67108865 [3,5,11,13,31,97,7669] .L)))))))))) (.W 8388609 [3,5,11,47,107,1609,1873] (.B 11967743 (.W 16777217 [3,7,71] (.W 33554433 [3,5,7,31] .L)) (.B 12581357 (.W 16777217 [3,71] (.W 33554433 [3,5,7,31,139] .L)) (.B 14434943 (.W 16777217 [3,7,71] (.W 33554433 [3,5,31,139] .L)) (.B 15378431 (.W 16777217 [3,7,71] (.W 33554433 [3,7,31,139] .L)) (.W 16777217 [3,5,7,11,71] (.B 23935487 (.W 33554433 [3,5,7,31] .L) (.W 33554433 [3,5,7,19,31,139,233,269,499] .L)))))))))) (by decide +kernel)
private theorem p122 : G l109 l108 2097153 := B 4194271 (by decide) p120 p121
private theorem p123 : G l109 l108 1048577 := W [3,5,7,11,71,211,241,659] (by decide +kernel) p122
private theorem p124 : G l92 l114 1048577 := L (.W 2097153 [3,5,7,11,71,211,241,659] (.B 4194271 (.W 4194305 [3,5,13] (.B 4811647 (.B 6290681 (.W 8388609 [5,7,11,47] (.W 16777217 [3,37] (.B 33554167 (.W 33554433 [3,5,31,139,227] .L) (.W 33554433 [3,5,31,139,227] .L)))) (.W 8388609 [5,7,11,47,1609] (.B 11967743 (.W 16777217 [3,37] (.B 33554167 (.W 33554433 [3,5,29,31] .L) (.W 33554433 [3,5,29,31] .L))) (.B 15378431 (.W 16777217 [3,37] (.B 33554167 (.W 33554433 [3,29,31,139] .L) (.W 33554433 [3,29,31,139] .L))) (.W 16777217 [3,11,19,37] (.B 23935487 (.B 33554167 (.W 33554433 [3,5,29,31] .L) (.W 33554433 [3,5,29,31] .L)) (.B 28869881 (.B 33554167 (.W 33554433 [5,29,31,139] .L) (.W 33554433 [5,29,31,139] .L)) (.B 33554167 (.W 33554433 [3,5,19,29,31,113,139,499] .L) (.W 33554433 [3,5,19,29,31,113,139,499] .L))))))))) (.B 6290681 (.W 8388609 [5,7,11,47] (.W 16777217 [3] (.B 33554167 (.W 33554433 [5,7,31,139,227] .L) (.W 33554433 [5,7,31,139,227] .L)))) (.W 8388609 [5,7,11,47,107,1609] (.B 11967743 (.W 16777217 [3] (.B 33554167 (.W 33554433 [3,5,7,29,31] .L) (.W 33554433 [3,5,7,29,31] .L))) (.B 14434943 (.W 16777217 [3] (.B 33554167 (.W 33554433 [3,5,29,31,139] .L) (.W 33554433 [3,5,29,31,139] .L))) (.B 15378431 (.W 16777217 [3] (.B 33554167 (.W 33554433 [3,7,29,31,139] .L) (.W 33554433 [3,7,29,31,139] .L))) (.W 16777217 [3,11,19] (.B 23935487 .L (.B 33554167 (.W 33554433 [5,7,19,29,31,113,139,269,499] .L) (.W 33554433 [5,7,19,29,31,113,139,269,499] .L))))))))))) (.W 4194305 [3,5,11,13] (.B 4811647 (.B 6290681 (.W 8388609 [3,5,11,47] (.W 16777217 [3,37,71] (.W 33554433 [3,5,31,139,227] .L))) (.W 8388609 [3,5,11,47,1609,1873] (.B 11967743 (.W 16777217 [3,37,71] .L) (.B 15378431 (.W 16777217 [3,37,71] .L) (.W 16777217 [3,5,11,19,37,71] (.B 23935487 .L (.B 28869881 .L (.W 33554433 [3,5,19,29,31,113,139,233,499] .L)))))))) (.B 6290681 (.W 8388609 [3,5,11,47] (.W 16777217 [3,71] .L)) (.W 8388609 [3,5,11,47,107,1609,1873] (.B 11967743 (.W 16777217 [3,71] .L) (.B 14434943 (.W 16777217 [3,71] .L) (.B 15378431 (.W 16777217 [3,71] .L) (.W 16777217 [3,5,11,19,71] .L)))))))))) (by decide +kernel)
private theorem p125 : G l92 l108 1048577 := B 2096893 (by decide) p123 p124
private theorem p126 : G l92 l91 1048577 := B 1994623 (by decide) p116 p125
private theorem p127 : G l92 l91 524289 := W [3,13] (by decide +kernel) p126
private theorem p128 : G l51 l115 524289 := L (.W 1048577 [3,13] (.B 1994623 (.W 2097153 [3,5,7,23,71,211,241,659] (.B 4194271 (.W 4194305 [3,5,7,13,61] (.B 4811647 (.W 8388609 [3,5,7,11,13,47] (.B 15378431 (.W 16777217 [3,7,37,1531] .L) (.W 16777217 [3,5,7,11,37,59,1531] .L))) (.W 8388609 [3,5,7,11,13,47,107] (.B 14434943 (.W 16777217 [3,7,1531] .L) (.B 15378431 (.W 16777217 [3,7,1531] .L) (.W 16777217 [3,5,7,11,59,1531] .L)))))) (.W 4194305 [3,5,7,11,13,61] (.B 4811647 (.W 8388609 [3,5,11,13,47,1873] (.B 15378431 (.W 16777217 [3,7,37,71,1531] .L) (.W 16777217 [3,5,7,11,37,59,71,1531] .L))) (.W 8388609 [3,5,11,13,47,107,1873] (.B 14434943 (.W 16777217 [3,7,71,1531] .L) (.B 15378431 (.W 16777217 [3,7,71,1531] .L) (.W 16777217 [3,5,7,11,59,71,1531] .L)))))))) (.W 2097153 [3,5,7,11,23,71,211,241,659] (.B 4194271 (.W 4194305 [3,5,7,13,61] (.B 4811647 (.W 8388609 [3,5,7,11,13,47,1609] (.B 11967743 (.W 16777217 [3,37,1531] .L) (.B 15378431 (.W 16777217 [3,37,1531] .L) (.W 16777217 [3,5,11,37,1531] .L)))) (.W 8388609 [3,5,7,11,13,47,107,1609] (.B 11967743 .L (.B 14434943 .L (.B 15378431 .L (.W 16777217 [3,5,11,1531] .L))))))) (.W 4194305 [3,5,7,11,13,61] (.B 4811647 (.W 8388609 [3,5,11,13,47,1609,1873] (.B 11967743 .L (.B 15378431 .L (.W 16777217 [3,5,11,37,71,1531] .L)))) (.W 8388609 [3,5,11,13,47,107,1609,1873] .L))))))) (by decide +kernel)
private theorem p129 : G l51 l91 524289 := B 1048447 (by decide) p127 p128
private theorem p130 : G l51 l91 262145 := W [3,5,7] (by decide +kernel) p129
private theorem p131 : G l51 l53 262145 := B 524287 (by decide) p96 p130
private theorem p132 : G l51 l53 131073 := W [3,11] (by decide +kernel) p131
private theorem p133 : G l51 l50 131073 := B 262111 (by decide) p45 p132
private theorem p134 : G l51 l50 65537 := W [3,5,7] (by decide +kernel) p133
private theorem p135 : G l120 l116 524289 := L (.W 1048577 [3,17] (.B 1994623 (.W 2097153 [3,5,7,71,211,241,659] (.W 4194305 [3,5,13,41] (.B 4811647 (.B 6291437 (.W 8388609 [3,11,47] (.W 16777217 [3,7,37,1447] (.W 33554433 [3,5,19,31] (.W 67108865 [3,5,29] .L)))) (.W 8388609 [3,5,7,11,29,47] (.B 15378431 (.W 16777217 [3,7,37,1447] (.W 33554433 [3,5,31] (.B 61513723 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29] .L)))) (.W 16777217 [3,5,7,11,37,59,1447] (.B 28869881 (.W 33554433 [3,5,31] (.W 67108865 [3,5,29] .L)) (.W 33554433 [3,5,13,19,31,499] (.W 67108865 [3,5,11,29,31,53,137,7669] .L))))))) (.B 6291437 (.W 8388609 [3,11,47] (.W 16777217 [3,7,1447] (.W 33554433 [3,5,7,19,31] .L))) (.W 8388609 [3,5,7,11,29,47,107] (.B 14434943 (.W 16777217 [3,7,1447] (.W 33554433 [3,5,31] .L)) (.B 15378431 (.W 16777217 [3,7,1447] (.W 33554433 [3,5,7,31] .L)) (.W 16777217 [3,5,7,11,59,1447] (.W 33554433 [3,5,7,13,19,31,269,499] .L))))))))) (.W 2097153 [3,5,7,11,71,211,241,659] (.W 4194305 [3,5,13,41] (.B 4811647 (.B 6291437 (.W 8388609 [3,5,11,47] (.W 16777217 [3,37,1447] (.W 33554433 [3,5,19,31,139] .L))) (.W 8388609 [3,5,7,11,29,47,1609] (.B 11967743 (.W 16777217 [3,37,1447] .L) (.B 15378431 (.W 16777217 [3,37,1447] .L) (.W 16777217 [3,5,7,11,37,1447] (.B 23935487 .L (.B 28869881 .L (.W 33554433 [3,5,13,19,31,139,499] .L)))))))) (.B 6291437 (.W 8388609 [3,5,11,47] (.W 16777217 [3,1447] .L)) (.W 8388609 [3,5,7,11,29,47,107,1609] (.B 11967743 (.W 16777217 [3,1447] .L) (.B 14434943 (.W 16777217 [3,1447] .L) (.B 15378431 (.W 16777217 [3,1447] .L) (.W 16777217 [3,5,7,11,1447] .L))))))))))) (by decide +kernel)
private theorem p136 : G l119 l121 524289 := L (.W 1048577 [3,17] (.B 1994623 (.W 2097153 [3,5,7,71,211,241,659] (.B 3145721 (.W 4194305 [3,5,41] (.B 4811647 (.W 8388609 [3,11,47] (.W 16777217 [3,7,19,37,1447] .L)) (.W 8388609 [3,11,47] (.W 16777217 [3,7,19,1447] .L)))) (.W 4194305 [3,5,13,41] (.B 4811647 (.W 8388609 [3,5,11,23,29,47] (.B 15378431 (.B 16777183 (.W 16777217 [3,7,37,1447] .L) (.W 16777217 [3,7,37,1447] .L)) (.B 16777183 (.W 16777217 [3,7,11,37,59,1447] .L) (.W 16777217 [3,7,11,37,47,59,1447] .L)))) (.W 8388609 [3,5,11,23,29,47,107] (.B 14434943 (.B 16777183 (.W 16777217 [3,7,1447] .L) (.W 16777217 [3,7,1447] .L)) (.B 15378431 (.B 16777183 (.W 16777217 [3,7,1447] .L) (.W 16777217 [3,7,1447] .L)) (.B 16777183 (.W 16777217 [3,7,11,59,1447] .L) (.W 16777217 [3,7,11,47,59,1447] .L))))))))) (.W 2097153 [3,5,7,11,71,211,241,659] (.B 3145721 (.W 4194305 [3,41] (.B 4811647 (.W 8388609 [3,5,11,47] (.W 16777217 [3,19,37,1447] .L)) (.W 8388609 [3,5,11,47] .L))) (.W 4194305 [3,5,13,41] (.B 4811647 (.W 8388609 [3,5,11,23,29,47,1609] (.B 11967743 .L (.B 15378431 .L (.B 16777183 (.W 16777217 [3,7,11,37,1447] .L) (.W 16777217 [3,7,11,37,47,1447] .L))))) (.W 8388609 [3,5,11,23,29,47,107,1609] .L))))))) (by decide +kernel)
private theorem p137 : G l119 l116 524289 := B 1048573 (by decide) p135 p136
private theorem p138 : G l119 l116 262145 := W [5,7] (by decide +kernel) p137
private theorem p139 : G l118 l122 262145 := L (.W 524289 [5,7] (.W 1048577 [3,17] (.B 1994623 (.W 2097153 [3,5,7,71,211,241,659] (.W 4194305 [3,5,13,41] .L)) (.W 2097153 [3,5,7,11,71,211,241,659] (.W 4194305 [3,5,13,41] .L))))) (by decide +kernel)
private theorem p140 : G l118 l116 262145 := B 524287 (by decide) p138 p139
private theorem p141 : G l117 l123 262145 := L (.B 524287 (.W 524289 [5,7] (.B 1048573 (.W 1048577 [3] (.B 1994623 (.W 2097153 [5,7,13,71,211,241,659] (.W 4194305 [3,5,7,13] (.B 4811647 (.B 6291437 (.W 8388609 [3,11,47,137] .L) (.W 8388609 [3,5,7,11,17,47,137] .L)) (.B 6291437 (.W 8388609 [3,11,47,137] .L) (.W 8388609 [3,5,7,11,17,47,107,137] .L))))) (.W 2097153 [5,7,11,13,71,211,241,659] (.W 4194305 [3,5,7,13] (.B 4811647 (.B 6291437 (.W 8388609 [5,11,47,137] .L) (.W 8388609 [5,7,11,17,47,137,1609] .L)) (.B 6291437 (.W 8388609 [5,11,47,137] .L) (.W 8388609 [5,7,11,17,47,107,137,1609] .L))))))) (.W 1048577 [3] (.B 1994623 (.W 2097153 [3,5,7,13,71,211,241,659] (.B 3145721 (.W 4194305 [3,5] (.B 4811647 (.W 8388609 [3,11,47,137] .L) (.W 8388609 [3,11,47,137] .L))) (.W 4194305 [3,5,7,13] (.B 4811647 (.W 8388609 [3,5,11,17,23,47,137] .L) (.W 8388609 [3,5,11,17,23,47,107,137] .L))))) (.W 2097153 [3,5,7,11,13,71,211,241,659] (.B 3145721 (.W 4194305 [3] .L) (.W 4194305 [3,5,7,13] .L))))))) (.W 524289 [5,7] (.W 1048577 [3] (.B 1994623 (.W 2097153 [5,7,13,71,211,241,659] (.W 4194305 [3,5,7,13] .L)) (.W 2097153 [5,7,11,13,71,211,241,659] (.W 4194305 [3,5,7,13] .L)))))) (by decide +kernel)
private theorem p142 : G l117 l116 262145 := B 524221 (by decide) p140 p141
private theorem p143 : G l117 l116 131073 := W [3] (by decide +kernel) p142
private theorem p144 : G l48 l124 131073 := L (.W 262145 [3] (.B 524287 (.W 524289 [3,5,7] (.B 1048447 (.B 1048573 (.W 1048577 [3] (.B 1994623 (.B 2096893 (.W 2097153 [5,7,71,211,241,659] (.W 4194305 [3,5,13] .L)) (.W 2097153 [5,7,71,211,241,659] (.W 4194305 [3,5,13] .L))) (.B 2096893 (.W 2097153 [5,7,11,71,211,241,659] (.W 4194305 [3,5,13] .L)) (.W 2097153 [5,7,11,71,211,241,659] (.W 4194305 [3,5,13] .L))))) (.W 1048577 [3] (.B 1994623 (.B 2096893 (.W 2097153 [3,5,7,71,211,241,659] (.B 3145721 (.W 4194305 [3,5] .L) (.W 4194305 [3,5,13] .L))) (.W 2097153 [3,5,7,71,211,241,659] (.B 3145721 (.W 4194305 [3,5] .L) (.W 4194305 [3,5,13] .L)))) (.B 2096893 (.W 2097153 [3,5,7,11,71,211,241,659] (.B 3145721 (.W 4194305 [3,5] .L) (.W 4194305 [3,5,13] .L))) (.W 2097153 [3,5,7,11,71,211,241,659] (.B 3145721 (.W 4194305 [3] .L) (.W 4194305 [3,5,13] .L))))))) (.B 1048573 (.W 1048577 [3] (.B 1994623 (.W 2097153 [3,5,7,23,71,211,241,659] (.W 4194305 [3,5,7,13,61] .L)) (.W 2097153 [3,5,7,11,23,71,211,241,659] (.W 4194305 [3,5,7,13,61] .L)))) (.W 1048577 [3] (.B 1994623 (.W 2097153 [3,5,7,23,71,211,241,659] (.B 3145721 .L (.W 4194305 [3,5,7,13,61] .L))) (.W 2097153 [3,5,7,11,23,71,211,241,659] .L)))))) (.W 524289 [3,5,7] (.B 1048447 (.W 1048577 [3] (.B 1994623 (.B 2096893 (.W 2097153 [5,7,71,211,241,659] .L) (.W 2097153 [5,7,71,211,241,659] .L)) (.B 2096893 (.W 2097153 [5,7,11,71,211,241,659] .L) (.W 2097153 [5,7,11,71,211,241,659] .L)))) (.W 1048577 [3] (.B 1994623 (.W 2097153 [3,5,7,23,71,211,241,659] .L) (.W 2097153 [3,5,7,11,23,71,211,241,659] .L))))))) (by decide +kernel)
private theorem p145 : G l48 l116 131073 := B 262111 (by decide) p143 p144
private theorem p146 : G l48 l116 65537 := W [3,5,7] (by decide +kernel) p145
private theorem p147 : G l48 l50 65537 := B 131071 (by decide) p134 p146
private theorem p148 : G l48 l47 65537 := B 75181 (by decide) p44 p147
private theorem p149 : G l48 l47 32769 := W [3,7] (by decide +kernel) p148
private theorem p150 : G l128 l125 131073 := L (.W 262145 [3,5,11] (.B 370441 (.B 524221 (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,13,17,179] (.B 1994623 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,11,71] .L))) (.W 1048577 [3,13,17,179] (.B 1994623 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,11,71] .L))))) (.W 524289 [3,5] (.W 1048577 [3,13,17,179] (.B 1994623 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,11,71] .L))))) (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,13,17,179] (.B 1994623 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,11,13,71] .L))) (.W 1048577 [3,13,17,179] (.B 1994623 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,11,13,71] .L))))) (.W 524289 [3,5] (.W 1048577 [3,13,17,179] .L)))) (.B 524221 (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,13,17] (.B 1994623 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,11,71] .L))) (.W 1048577 [3,13,17] (.B 1994623 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,11,71] .L))))) (.W 524289 [3,5] (.W 1048577 [3,13,17] .L))) (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,13,17] (.B 1994623 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,11,13,71] .L))) (.W 1048577 [3,13,17] .L))) (.W 524289 [3,5] (.W 1048577 [3,13,17] .L)))))) (by decide +kernel)
private theorem p151 : G l127 l129 131073 := L (.W 262145 [3,5,11] (.B 370441 (.B 524287 (.W 524289 [3,5] (.B 1048447 (.B 1048573 (.W 1048577 [3,13,17,179] (.B 1994623 (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 2096893 (.W 2097153 [3,5,7,11,71] .L) (.W 2097153 [3,5,7,11,71] .L)))) (.W 1048577 [3,13,17,179] .L)) (.B 1048573 (.W 1048577 [3,13,17,179] .L) (.W 1048577 [3,13,17,179] .L)))) (.W 524289 [3,5] (.B 1048447 (.W 1048577 [3,13,17,179] .L) (.W 1048577 [3,13,17,179] .L)))) (.B 524287 (.W 524289 [3,5] (.B 1048447 (.B 1048573 (.W 1048577 [3,13,17] .L) (.W 1048577 [3,13,17] .L)) (.B 1048573 (.W 1048577 [3,13,17] .L) (.W 1048577 [3,13,17] .L)))) (.W 524289 [3,5] (.B 1048447 (.W 1048577 [3,13,17] .L) (.W 1048577 [3,13,17] .L)))))) (by decide +kernel)
private theorem p152 : G l127 l125 131073 := B 262111 (by decide) p150 p151
private theorem p153 : G l126 l130 131073 := L (.B 262111 (.W 262145 [3,5,7,11] (.B 524221 (.B 524287 (.W 524289 [3,5,7,47] (.B 1048573 (.W 1048577 [3,7,13,17] .L) (.W 1048577 [3,7,13,17] .L))) (.W 524289 [3,5,7,47] (.W 1048577 [3,7,13,17] .L))) (.B 524287 (.W 524289 [3,5,7,47] (.B 1048573 (.W 1048577 [3,7,13,17] .L) (.W 1048577 [3,7,13,17] .L))) (.W 524289 [3,5,7,47] (.W 1048577 [3,7,13,17] .L))))) (.W 262145 [3,5,7,11] (.B 524287 (.W 524289 [3,5,7,47] (.B 1048447 (.B 1048573 (.W 1048577 [3,7,13,17] .L) (.W 1048577 [3,7,13,17] .L)) (.B 1048573 (.W 1048577 [3,7,11,13,17] .L) (.W 1048577 [3,7,11,13,17] .L)))) (.W 524289 [3,5,7,47] (.B 1048447 (.W 1048577 [3,7,13,17] .L) (.W 1048577 [3,7,11,13,17] .L)))))) (by decide +kernel)
private theorem p154 : G l126 l125 131073 := B 185221 (by decide) p152 p153
private theorem p155 : G l126 l125 65537 := W [3,5,7] (by decide +kernel) p154
private theorem p156 : G l43 l131 65537 := L (.W 131073 [3,5,7] (.B 185221 (.B 262111 (.W 262145 [3,5] (.B 370441 (.B 524221 (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,17,179] .L) (.W 1048577 [3,17,179] .L))) (.W 524289 [3,5] (.W 1048577 [3,17,179] .L))) (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,17,179] .L) (.W 1048577 [3,17,179] .L))) (.W 524289 [3,5] (.W 1048577 [3,17,179] .L)))) (.B 524221 (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,17] .L) (.W 1048577 [3,17] .L))) (.W 524289 [3,5] (.W 1048577 [3,17] .L))) (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,17] .L) (.W 1048577 [3,17] .L))) (.W 524289 [3,5] .L))))) (.W 262145 [3,5] (.B 370441 (.B 524287 (.W 524289 [3,5] (.B 1048447 (.B 1048573 (.W 1048577 [3,17,179] .L) (.W 1048577 [3,17,179] .L)) (.B 1048573 (.W 1048577 [3,17,179] .L) (.W 1048577 [3,17,179] .L)))) (.W 524289 [3,5] .L)) (.B 524287 (.W 524289 [3,5] (.B 1048447 (.B 1048573 (.W 1048577 [3,17] .L) (.W 1048577 [3,17] .L)) (.B 1048573 (.W 1048577 [3,17] .L) (.W 1048577 [3,17] .L)))) (.W 524289 [3,5] .L))))) (.B 262111 (.W 262145 [3,5,7] (.B 524221 (.B 524287 (.W 524289 [3,5,7,47] (.B 1048573 (.W 1048577 [3,7,13,17] .L) (.W 1048577 [3,7,13,17] .L))) (.W 524289 [3,5,7,47] .L)) (.B 524287 (.W 524289 [3,5,7,47] (.B 1048573 (.W 1048577 [3,7,13,17] .L) (.W 1048577 [3,7,13,17] .L))) (.W 524289 [3,5,7,47] .L)))) (.W 262145 [3,5,7] (.B 524287 (.W 524289 [3,5,7,47] .L) (.W 524289 [3,5,7,47] .L)))))) (by decide +kernel)
private theorem p157 : G l43 l125 65537 := B 131071 (by decide) p155 p156
private theorem p158 : G l43 l125 32769 := W [3,7] (by decide +kernel) p157
private theorem p159 : G l43 l47 32769 := B 37591 (by decide) p149 p158
private theorem p160 : G l43 l47 16385 := W [3,5,7,19] (by decide +kernel) p159
private theorem p161 : G l43 l45 16385 := B 20023 (by decide) p43 p160
private theorem p162 : G l43 l45 8193 := W [3,5] (by decide +kernel) p161
private theorem p163 : G l43 l42 8193 := B 16381 (by decide) p42 p162
private theorem p164 : G l134 l132 16385 := L .U (by decide +kernel)
private theorem p165 : G l137 l135 65537 := L .U (by decide +kernel)
private theorem p166 : G l144 l138 4194305 := L .U (by decide +kernel)
private theorem p167 : G l146 l145 4194305 := L .U (by decide +kernel)
private theorem p168 : G l148 l147 8388609 := L .U (by decide +kernel)
private theorem p169 : G l150 l149 8388609 := L (.W 16777217 [3,13] (.B 33554167 .U (.W 33554433 [3,5,31] (.W 67108865 [3,5,19] (.B 82018303 (.W 134217729 [3,7,13,229] (.W 268435457 [3,5,283] (.W 536870913 [3,5,7,233] (.B 656146423 (.W 1073741825 [3,5,11] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,31] (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,7,43,1613] (.W 17179869185 [3,5,29,47] .L)))) (.W 2147483649 [3,5,31] (.W 4294967297 [3,5,241] (.W 8589934593 [3,7,43,1613] .L)))) (.B 2147483647 (.W 2147483649 [3,5,31] (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,5,7,43,1613] (.W 17179869185 [3,5,47] .L)))) (.W 2147483649 [3,5,31] (.W 4294967297 [3,5,241] (.W 8589934593 [3,5,7,43,1613] .L)))))) (.W 1073741825 [3,5,11] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,31] (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,7,43] .L))) (.W 2147483649 [3,31] (.W 4294967297 [3,5,241] .L))) (.B 2147483647 (.W 2147483649 [3,31] (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,5,7,43] .L))) (.W 2147483649 [3,31] (.W 4294967297 [3,5,241] .L))))))))) (.W 134217729 [3,7,13,229] (.W 268435457 [3,5,283] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,11] .L))))))))) (by decide +kernel)
private theorem p170 : G l153 l151 16777217 := L (.B 33554167 .U (.W 33554433 [3,5,31] (.B 61513723 .U (.W 67108865 [3,5,397] (.W 134217729 [3,7,13,229] (.W 268435457 [3,5,7,131,283] (.W 536870913 [3,5,7,167,233] (.W 1073741825 [3,5,7,89,1483] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,31,727] (.B 4261412863 (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,5,7,43] (.W 17179869185 [3,5,23,29,1823] (.W 34359738369 [3,7,31] (.W 68719476737 [3,5,13,17] (.B 137437872127 (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,11,127,677,1511] .L)) (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,127,677,1511] .L)))))))) (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,7,11,31,43,3079] (.W 17179869185 [3,5,23,29,131,1823] (.W 34359738369 [3,7,11,23,31,199] (.W 68719476737 [3,5,13,17] .L))))))) (.W 2147483649 [3,31,727] (.B 4261412863 (.W 4294967297 [3,5,241] (.W 8589934593 [3,5,7,43] (.W 17179869185 [3,5,23,29,1823] (.W 34359738369 [3,7,31] .L)))) (.W 4294967297 [3,5,241] (.W 8589934593 [3,7,11,31,43,3079] (.W 17179869185 [3,5,23,29,131,1823] (.W 34359738369 [3,7,11,23,31,199] .L))))))) (.B 2147483647 (.W 2147483649 [3,31,727] (.B 4261412863 (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,5,7,43] (.W 17179869185 [3,5,23,1823] (.W 34359738369 [3,7,31] .L)))) (.W 4294967297 [3,5,11,241,9241] (.W 8589934593 [3,5,7,11,31,43,3079] (.W 17179869185 [3,5,17,23,131,1823] (.W 34359738369 [3,7,11,23,31,199] .L)))))) (.W 2147483649 [3,31,727] (.B 4261412863 (.W 4294967297 [3,5,241] (.W 8589934593 [3,5,7,43] (.W 17179869185 [3,5,23,1823] .L))) (.W 4294967297 [3,5,11,241] (.W 8589934593 [3,5,7,11,31,43,3079] (.W 17179869185 [3,5,17,23,131,1823] .L))))))))))))))) (by decide +kernel)
private theorem p171 : G l156 l154 33554433 := L .U (by decide +kernel)
private theorem p172 : G l158 l157 33554433 := L .U (by decide +kernel)
private theorem p173 : G l155 l159 134217729 := L (.W 268435457 [3,5,7,131,283] (.W 536870913 [3,5,7,167,233] (.B 1073733343 (.W 1073741825 [3,5,7,89] (.B 2147477503 .U (.B 2147483647 .U (.W 2147483649 [3,5,727,7247] (.B 4261412863 (.W 4294967297 [3,5,241] (.W 8589934593 [3,5,7,11,17] (.W 17179869185 [3,5,1823] (.W 34359738369 [3,5,7,31] (.W 68719476737 [3,5,13] (.W 137438953473 [3,5,7,19,223] (.W 274877906945 [3,5,11,127] .L))))))) (.W 4294967297 [3,5,11,241] (.W 8589934593 [3,5,7,11,17,31] (.B 17042530303 (.W 17179869185 [3,5,1823] (.W 34359738369 [3,5,7,31] (.W 68719476737 [3,5,13] .L))) (.W 17179869185 [3,5,17,1823] (.W 34359738369 [3,5,7,23,31,199] (.W 68719476737 [3,5,7,13,17] .L))))))))))) (.W 1073741825 [3,5,7,89] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,727,7247] (.B 4261412863 (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,5,7,11] (.W 17179869185 [3,5,17,29,1823] (.W 34359738369 [3,7,31] (.W 68719476737 [3,5,13,17] (.W 137438953473 [3,5,19,223] (.W 274877906945 [3,5,11,79,127,1511] .L))))))) (.W 4294967297 [3,5,241,9241] (.B 8522758417 (.W 8589934593 [3,7,11] (.W 17179869185 [3,5,29,41,1823] (.W 34359738369 [3,7,31] (.W 68719476737 [3,5,13,17] (.W 137438953473 [3,19,223] .L))))) (.W 8589934593 [3,7,11,31] (.B 17042530303 (.W 17179869185 [3,5,17,29,1823] (.W 34359738369 [3,5,31] (.W 68719476737 [3,5,13,17] .L))) (.W 17179869185 [3,5,17,29,1823] (.W 34359738369 [3,7,23,31,199,74887] (.W 68719476737 [3,5,13,17] .L))))))))) (.W 2147483649 [3,727,7247] (.B 4261412863 (.W 4294967297 [3,5,241] (.W 8589934593 [3,5,7,11] (.W 17179869185 [3,5,17,29,1823] (.W 34359738369 [3,7,31] .L)))) (.W 4294967297 [3,5,241] (.B 8522758417 (.W 8589934593 [3,7,11] (.W 17179869185 [3,5,29,41,1823] (.W 34359738369 [3,7,31] .L))) (.W 8589934593 [3,7,11,31] (.B 17042530303 (.W 17179869185 [3,5,17,29,1823] (.W 34359738369 [3,5,31] .L)) (.W 17179869185 [3,5,17,29,1823] (.W 34359738369 [3,7,23,31,199,74887] .L))))))))) (.B 2147483647 (.W 2147483649 [3,727,7247] (.B 4261412863 (.W 4294967297 [3,5,241,9241] (.W 8589934593 [3,5,7,11] (.W 17179869185 [3,5,17,1823] (.W 34359738369 [3,5,7,31] .L)))) (.W 4294967297 [3,5,11,241,9241] (.B 8522758417 (.W 8589934593 [3,5,7,11] (.W 17179869185 [3,5,41,1823] (.W 34359738369 [3,5,7,31] .L))) (.W 8589934593 [3,5,7,11,31] (.B 17042530303 (.W 17179869185 [3,5,17,1823] (.W 34359738369 [3,5,7,31] .L)) (.W 17179869185 [3,5,17,1823] (.W 34359738369 [3,5,7,23,31,199,74887] .L)))))))) (.W 2147483649 [3,727,7247] (.B 4261412863 (.W 4294967297 [3,5,241] (.W 8589934593 [3,5,7,11] (.W 17179869185 [3,5,17,1823] .L))) (.W 4294967297 [3,5,11,241] (.B 8522758417 (.W 8589934593 [3,5,7,11] (.W 17179869185 [3,5,41,1823] .L)) (.W 8589934593 [3,5,7,11,31] (.B 17042530303 (.W 17179869185 [3,5,17,1823] .L) (.W 17179869185 [3,5,17,1823] .L))))))))))))) (by decide +kernel)
private theorem p174 : G l155 l159 67108865 := W [3,7,13,1381] (by decide +kernel) p173
private theorem p175 : G l155 l159 33554433 := W [3,5,17] (by decide +kernel) p174
private theorem p176 : G l155 l157 33554433 := B 66572383 (by decide) p172 p175
private theorem p177 : G l155 l154 33554433 := B 61513723 (by decide) p171 p176
private theorem p178 : G l155 l154 16777217 := W [3,5,31] (by decide +kernel) p177
private theorem p179 : G l152 l160 16777217 := L (.W 33554433 [3,5,31] (.B 61513723 (.B 66572383 .U (.W 67108865 [3,5] (.W 134217729 [3,5,7,13,229,1381] (.W 268435457 [3,5,7,131,283] (.W 536870913 [3,5,7,11,167,233] (.W 1073741825 [3,5,7] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,31,727,7247] .L) (.W 2147483649 [3,5,31,727,7247] .L)) (.B 2147483647 (.W 2147483649 [3,5,31,727,7247] .L) (.W 2147483649 [3,5,31,727,7247] .L))))))))) (.B 66572383 (.W 67108865 [3,5] (.W 134217729 [3,5,7,13,229] (.W 268435457 [3,5,283] (.W 536870913 [3,5,7,19,233] (.W 1073741825 [3,5,89] .L))))) (.W 67108865 [3,5] (.W 134217729 [3,7,13,229,1381] (.W 268435457 [3,5,7,131,283] (.W 536870913 [3,5,7,167,233] .L))))))) (by decide +kernel)
private theorem p180 : G l152 l154 16777217 := B 33554167 (by decide) p178 p179
private theorem p181 : G l152 l151 16777217 := B 33548287 (by decide) p170 p180
private theorem p182 : G l152 l151 8388609 := W [3,5,13,113] (by decide +kernel) p181
private theorem p183 : G l164 l161 33554433 := L (.W 67108865 [3,5,17,397] (.B 82018303 (.W 134217729 [3,7,13] (.W 268435457 [3,5,13,283] (.W 536870913 [3,5,233] (.B 656146423 (.B 1073733343 (.W 1073741825 [3,5,1483] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241,9241] (.W 8589934593 [3,7,17,1613] (.W 17179869185 [3,5,23,29] (.W 34359738369 [3,5,31] .L))))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241] (.W 8589934593 [3,7,17,1613] (.W 17179869185 [3,5,23,29] .L))))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241,9241] (.W 8589934593 [3,5,7,17,1613] (.W 17179869185 [3,5,23] .L)))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241] (.W 8589934593 [3,5,7,17,1613] (.W 17179869185 [3,5,23] .L))))))) (.W 1073741825 [3,5,1483] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241,9241] (.W 8589934593 [3,7,1613] (.W 17179869185 [3,5,17,23,29] .L)))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241] (.W 8589934593 [3,7,1613] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241,9241] (.W 8589934593 [3,5,7,1613] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241] (.W 8589934593 [3,5,7,1613] .L))))))) (.B 1073733343 (.W 1073741825 [3,5,1483] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241,9241] (.W 8589934593 [3,7,17] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241] (.W 8589934593 [3,7,17] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241,9241] (.W 8589934593 [3,5,7,17] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,53,241] (.W 8589934593 [3,5,7,17] .L)))))) (.W 1073741825 [3,5,1483] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,5,53,241,9241] (.W 8589934593 [3,7] .L))) (.W 2147483649 [3] (.W 4294967297 [3,5,53,241] .L))) (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,5,53,241,9241] (.W 8589934593 [3,5,7] .L))) (.W 2147483649 [3] (.W 4294967297 [3,5,53,241] .L)))))))))) (.W 134217729 [3,7,13] (.W 268435457 [3,5,13,283] (.W 536870913 [3,5,233] (.B 1073733343 (.W 1073741825 [3,5,1483] .L) (.W 1073741825 [3,5,1483] .L))))))) (by decide +kernel)
private theorem p184 : G l163 l165 33554433 := L (.W 67108865 [3,5,7,11,17,53,83,397,3343,7669] (.B 82018303 (.W 134217729 [3,5,7,13,19] (.B 201325001 (.W 268435457 [3,5,7,131,283] (.W 536870913 [3,5,167,233] (.B 656146423 (.B 805300003 (.W 1073741825 [3,5,7,1483] .L) (.W 1073741825 [3,5,7,1483] .L)) (.B 805300003 (.W 1073741825 [3,5,7,1483] .L) (.W 1073741825 [3,5,7,1483] .L))))) (.W 268435457 [3,5,7,23,109,131,283,1223] (.B 442822271 (.W 536870913 [3,5,233] (.B 656146423 (.B 1073733343 (.W 1073741825 [3,5,7,1483] .L) (.W 1073741825 [3,5,7,1483] .L)) (.B 1073733343 (.W 1073741825 [3,5,7,1483] .L) (.W 1073741825 [3,5,7,1483] .L)))) (.W 536870913 [3,5,7,23,47,167,233,967] (.B 656146423 (.B 799014911 (.B 1073733343 (.W 1073741825 [3,5,1483] .L) (.W 1073741825 [3,5,1483] .L)) (.B 805300007 (.W 1073741825 [3,5,7,1483] .L) (.B 1073733343 (.W 1073741825 [3,5,7,13,47,1483,51349] .L) (.W 1073741825 [3,5,7,13,47,1483,51349] .L)))) (.B 799014911 (.B 1073733343 (.W 1073741825 [3,5,1483] .L) (.W 1073741825 [3,5,1483] .L)) (.B 805300007 (.W 1073741825 [3,5,7,1483] .L) (.B 1073733343 (.W 1073741825 [3,5,7,13,47,1483,51349] .L) (.W 1073741825 [3,5,7,13,47,1483,51349] .L)))))))))) (.W 134217729 [3,5,7,13,19,2243] (.B 201325001 (.W 268435457 [3,5,7,131,283,3539] (.W 536870913 [3,5,167,233] .L)) (.W 268435457 [3,5,7,23,83,89,109,131,283,1223,3539] (.B 442822271 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,7,19,47,167,233,967] .L))))))) (by decide +kernel)
private theorem p185 : G l163 l161 33554433 := B 49938431 (by decide) p183 p184
private theorem p186 : G l163 l161 16777217 := W [3,5,13,17,19,31,499] (by decide +kernel) p185
private theorem p187 : G l162 l166 16777217 := L (.W 33554433 [3,5,13,17,19,31,499] (.B 49938431 (.W 67108865 [3,5,397] (.B 82018303 (.W 134217729 [3,7,13,229] (.W 268435457 [3,5,13,283] (.W 536870913 [3,5,7,233] .L))) (.W 134217729 [3,7,13,229] (.W 268435457 [3,5,13,283] (.W 536870913 [3,5,7,233] .L))))) (.W 67108865 [3,5,7,11,53,83,397,2707,3343,7669] (.B 82018303 (.W 134217729 [3,5,7,13,19,41,229] (.W 268435457 [3,5,7,13,23,109,131,283,1223] (.B 442822271 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,23,47,167,233,967] .L)))) (.W 134217729 [3,5,7,13,19,41,229,2243] (.W 268435457 [3,5,7,13,23,83,89,109,131,283,1223,3539] (.B 442822271 .L (.W 536870913 [3,5,7,19,47,167,233,967] .L)))))))) (by decide +kernel)
private theorem p188 : G l162 l161 16777217 := B 33554167 (by decide) p186 p187
private theorem p189 : G l143 l167 16777217 := L (.B 33554167 (.W 33554433 [3,5,11,13,17,19,31,499] (.B 49929287 (.W 67108865 [3,5,17] (.B 82018303 (.W 134217729 [3,7,13] (.W 268435457 [3,5,7,283] (.W 536870913 [3,5,233] .L))) (.W 134217729 [3,7,13] (.W 268435457 [3,5,7,283] (.W 536870913 [3,5,233] .L))))) (.B 49938431 (.W 67108865 [3,5,17] (.B 82018303 (.W 134217729 [3,7,13,1381] (.W 268435457 [3,5,13,283] (.W 536870913 [3,5,7,233] .L))) (.W 134217729 [3,5,7,13,1381] (.W 268435457 [3,5,13,283] (.W 536870913 [3,5,7,23,233] .L))))) (.B 66572383 (.W 67108865 [3,5,11,17,53,83,7669] (.B 82018303 (.W 134217729 [3,5,7,13,19] (.B 201325001 (.W 268435457 [3,5,283] (.W 536870913 [3,5,19,233] .L)) (.W 268435457 [3,5,283,1223] (.B 399434297 (.W 536870913 [3,5,233] .L) (.B 442822271 (.W 536870913 [3,5,19,233] .L) (.W 536870913 [3,5,7,19,23,47,233,967] .L)))))) (.W 134217729 [3,5,7,13,19] (.B 201325001 (.W 268435457 [3,283] (.W 536870913 [3,5,19,233] .L)) (.W 268435457 [3,5,83,283,1223] (.B 399434297 (.W 536870913 [3,5,233] .L) (.B 442822271 (.W 536870913 [3,5,19,233] .L) (.W 536870913 [3,5,7,19,47,233,967] .L)))))))) (.W 67108865 [3,5,7,11,17,53,83,3343,7669] (.B 82018303 (.W 134217729 [3,5,7,11,13,19,1381] (.B 201325001 (.W 268435457 [3,5,7,131,283] (.W 536870913 [3,5,7,167,233] .L)) (.W 268435457 [3,5,7,19,31,109,131,283,1223] (.B 442822271 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,23,47,167,233,967,22699] .L))))) (.W 134217729 [3,5,7,11,13,19,1381,2243] (.B 201325001 (.W 268435457 [3,5,7,131,283,3539] .L) (.W 268435457 [3,5,7,19,31,83,89,109,131,197,283,1223,3539] (.B 442822271 .L (.W 536870913 [3,5,7,19,23,47,167,233,967,22699] .L))))))))))) (.W 33554433 [3,5,11,13,17,19,31,499] (.B 49929287 (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,7,13,229] (.W 268435457 [3,5,7,283] .L)) (.W 134217729 [3,7,13,229] (.W 268435457 [3,7,283] .L)))) (.B 49938431 (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,7,13,229,1381] (.W 268435457 [3,5,13,283] .L)) (.W 134217729 [3,5,7,13,229,1381] (.W 268435457 [3,13,283] .L)))) (.B 66572383 (.W 67108865 [3,5,11,53,83,2707,7669] (.B 82018303 (.W 134217729 [3,5,7,13,19,41,229] (.W 268435457 [3,5,13,283,1223] .L)) (.W 134217729 [3,5,7,13,19,41,229] (.W 268435457 [3,5,13,83,283,1223] .L)))) (.W 67108865 [3,5,7,11,17,53,83,2707,3343,7669] (.B 82018303 (.W 134217729 [3,5,7,11,13,19,41,229,1381] (.W 268435457 [3,5,7,13,19,31,109,131,283,1223] .L)) (.W 134217729 [3,5,7,11,13,19,41,229,1381,2243] (.W 268435457 [3,5,7,13,19,31,83,89,109,131,197,283,1223,3539] .L))))))))) (by decide +kernel)
private theorem p190 : G l143 l161 16777217 := B 33548287 (by decide) p188 p189
private theorem p191 : G l143 l161 8388609 := W [3,5,11,13,23,113] (by decide +kernel) p190
private theorem p192 : G l143 l151 8388609 := B 15378431 (by decide) p182 p191
private theorem p193 : G l143 l149 8388609 := B 12482321 (by decide) p169 p192
private theorem p194 : G l143 l147 8388609 := B 10172191 (by decide) p168 p193
private theorem p195 : G l143 l147 4194305 := W [3,5,7,11,19,29,47,73] (by decide +kernel) p194
private theorem p196 : G l143 l145 4194305 := B 7629143 (by decide) p167 p195
private theorem p197 : G l143 l138 4194305 := B 6291437 (by decide) p166 p196
private theorem p198 : G l143 l138 2097153 := W [3,5,11,13,41,113,347] (by decide +kernel) p197
private theorem p199 : G l169 l168 4194305 := L (.W 8388609 [3,7,11,47] (.B 10172191 (.W 16777217 [3,13,71] (.B 33548287 (.W 33554433 [3,19,31,151] (.B 67108351 (.W 67108865 [3,5,397] (.W 134217729 [3,7,11,31] (.W 268435457 [3,5,283] (.B 402651967 (.B 536866807 (.W 536870913 [3,41,233] .L) (.W 536870913 [3,41,233] .L)) (.B 536866807 (.W 536870913 [3,41,233] .L) (.W 536870913 [3,41,233] .L)))))) (.W 67108865 [3,5,397] (.W 134217729 [3,7,11] (.W 268435457 [3,5,11,283] (.B 402651967 (.W 536870913 [3,41,233] .L) (.W 536870913 [3,41,233] .L))))))) (.W 33554433 [3,19,31,151] (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,7,11,31,1381] (.W 268435457 [3,283] .L))) (.W 67108865 [3,5] (.W 134217729 [3,7,11,1381] (.W 268435457 [3,11,283] .L))))))) (.W 16777217 [3,5,13,71,113] (.B 33292033 (.B 33548287 (.W 33554433 [3,5,19,31] (.W 67108865 [3,5,397] (.B 82018303 (.W 134217729 [3,7,11] (.W 268435457 [3,5,17,283] .L)) (.W 134217729 [3,7,11] .L)))) (.W 33554433 [3,5,19,31] (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,7,11,1381] .L) (.W 134217729 [3,5,7,11,1381] .L))))) (.B 33548287 (.W 33554433 [3,5,19,31] (.B 67108351 (.W 67108865 [3,5,7,397] (.B 82018303 (.W 134217729 [3,7,11,31] (.W 268435457 [3,5,7,283] .L)) (.W 134217729 [3,7,11,31] .L))) (.W 67108865 [3,5,7,397] (.B 82018303 (.W 134217729 [3,5,7,11] .L) (.W 134217729 [3,5,7,11] .L))))) (.W 33554433 [3,5,19,31] (.B 66572383 (.B 67108351 (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,5,7,11,31] .L) (.W 134217729 [3,5,7,11,31] .L))) (.W 67108865 [3,5] (.B 82018303 (.W 134217729 [3,5,7,11] .L) (.W 134217729 [3,5,7,11] .L)))) (.B 67108351 (.W 67108865 [3,5,7] (.B 82018303 (.W 134217729 [3,7,11,31,1381] .L) (.W 134217729 [3,5,7,11,31,1381] .L))) (.W 67108865 [3,5,7] (.B 82018303 (.W 134217729 [3,5,7,11,1381] .L) (.W 134217729 [3,5,7,11,1381] .L))))))))))) (by decide +kernel)
private theorem p200 : G l171 l170 4194305 := L (.W 8388609 [3,7,47] (.W 16777217 [3,13,71] (.B 30516571 (.B 33548287 (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,13,397] (.W 134217729 [3,7,13,31] .L)) (.W 67108865 [3,5,13,397] (.W 134217729 [3,7,13] .L)))) (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,13] (.W 134217729 [3,7,13,31,1381] .L)) (.W 67108865 [3,5,13] (.W 134217729 [3,7,13,1381] .L))))) (.B 33548287 (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,397] (.W 134217729 [3,7,13,31] .L)) (.W 67108865 [3,5,397] (.W 134217729 [3,7,13] .L)))) (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,7,13,31,1381] .L)) (.W 67108865 [3,5] (.W 134217729 [3,7,13,1381] .L)))))))) (by decide +kernel)
private theorem p201 : G l173 l172 8388609 := L (.W 16777217 [3,5,11,13,71] (.B 33548287 (.W 33554433 [3,5,13,17,19,31,151,233] (.B 67108351 (.W 67108865 [3,5,53,83,397,7669] (.B 122066291 (.W 134217729 [3,7,13,31] .L) (.W 134217729 [3,5,7,13,19,31] .L))) (.W 67108865 [3,5,53,83,97,397,7669] (.B 122066291 (.W 134217729 [3,7,13] .L) (.W 134217729 [3,5,7,13,19] .L))))) (.W 33554433 [3,5,13,17,19,31,151,233] (.B 67108351 (.W 67108865 [3,5,17,53,83,7669] (.B 122066291 .L (.W 134217729 [3,5,7,11,13,19,31,1381] .L))) (.W 67108865 [3,5,17,53,83,97,7669] (.B 122066291 .L (.W 134217729 [3,5,7,11,13,19,1381] .L))))))) (by decide +kernel)
private theorem p202 : G l142 l174 8388609 := L (.B 12482321 (.W 16777217 [3,13,71] (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,19] .L) (.W 67108865 [3,5,19] .L)))) (.B 15378431 (.W 16777217 [3,5,13,71,113] (.B 33292033 (.B 33548287 (.W 33554433 [3,5,31] (.B 61513723 (.W 67108865 [3,5,397] (.W 134217729 [3,5,7,13] .L)) (.W 67108865 [3,5,397] .L))) (.W 33554433 [3,5,31] (.B 61513723 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)))) (.B 33548287 (.W 33554433 [3,5,31] (.B 61513723 (.B 67108351 (.W 67108865 [3,5,397] (.W 134217729 [3,5,7,13,31] .L)) (.W 67108865 [3,5,397] (.W 134217729 [3,5,7,13] .L))) (.B 67108351 (.W 67108865 [3,5,397] (.W 134217729 [3,7,13,31] .L)) (.W 67108865 [3,5,397] .L)))) (.W 33554433 [3,5,31] (.B 61513723 (.B 66572383 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,13,31,1381] .L)) (.W 67108865 [3,5] .L))) (.B 66572383 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)))))))) (.W 16777217 [3,5,11,13,23,71,113] (.B 33292033 (.B 33548287 (.W 33554433 [3,5,13,17,19,31,499] (.W 67108865 [3,5,11,53,83,397,7669] .L)) (.W 33554433 [3,5,13,17,19,31,499] (.W 67108865 [3,5,11,17,53,83,7669] .L))) (.B 33548287 (.W 33554433 [3,5,13,17,19,31,233,499] (.B 49938431 (.B 67108351 (.W 67108865 [3,5,397] .L) (.W 67108865 [3,5,397] .L)) (.B 67108351 (.W 67108865 [3,5,7,11,53,83,397,3343,7669] .L) (.W 67108865 [3,5,7,11,53,83,97,397,3343,7669] .L)))) (.W 33554433 [3,5,11,13,17,19,31,233,499] (.B 49929287 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 49938431 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 66572383 (.B 67108351 (.W 67108865 [3,5,11,53,83,7669] .L) (.W 67108865 [3,5,11,53,83,97,7669] .L)) (.B 67108351 (.W 67108865 [3,5,7,11,17,53,83,3343,7669] .L) (.W 67108865 [3,5,7,11,17,53,83,97,3343,7669] .L))))))))))) (by decide +kernel)
private theorem p203 : G l142 l172 8388609 := B 10172191 (by decide) p201 p202
private theorem p204 : G l142 l172 4194305 := W [3,5,7,11,19,29,47,73,1873] (by decide +kernel) p203
private theorem p205 : G l142 l170 4194305 := B 7629143 (by decide) p200 p204
private theorem p206 : G l142 l168 4194305 := B 6291437 (by decide) p199 p205
private theorem p207 : G l142 l168 2097153 := W [3,5,11,13,41,113,347] (by decide +kernel) p206
private theorem p208 : G l142 l138 2097153 := B 4194271 (by decide) p198 p207
private theorem p209 : G l142 l138 1048577 := W [3,5,7,71,233,659] (by decide +kernel) p208
private theorem p210 : G l177 l175 4194305 := L (.W 8388609 [3,5,7,11,47] (.B 10172191 (.W 16777217 [3] (.B 33548287 (.B 33554167 (.W 33554433 [7,19,31,151] .L) (.W 33554433 [7,19,31,151] .L)) (.B 33554167 (.W 33554433 [7,19,31,151] .L) (.W 33554433 [7,19,31,151] .L)))) (.W 16777217 [3,5,11,113] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,7,19,31] .L) (.W 33554433 [3,5,7,19,31] .L)) (.B 33554167 (.W 33554433 [3,5,7,19,31] .L) (.W 33554433 [3,5,7,19,31] .L)))))) (by decide +kernel)
private theorem p211 : G l176 l178 4194305 := L (.B 7629143 (.W 8388609 [5,7,47] (.W 16777217 [3] (.B 30516571 (.B 33548287 (.B 33554167 (.W 33554433 [5,7,31] .L) (.W 33554433 [5,7,31] .L)) (.B 33554167 (.W 33554433 [5,7,31] .L) (.W 33554433 [5,7,31] .L))) (.B 33548287 (.B 33554167 (.W 33554433 [5,7,31] .L) (.W 33554433 [5,7,31] .L)) (.B 33554167 (.W 33554433 [5,7,31] .L) (.W 33554433 [5,7,31] .L)))))) (.W 8388609 [3,5,7,11,29,47,73,113] (.B 10172191 (.B 13838207 (.W 16777217 [3] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,31,151] .L) (.W 33554433 [3,5,31,151] .L)) (.B 33554167 (.W 33554433 [3,5,31,151] .L) (.W 33554433 [3,5,31,151] .L)))) (.W 16777217 [3,5,11,13] (.B 33548287 (.B 33554167 (.W 33554433 [5,7,13,19,31,151] .L) (.W 33554433 [5,7,13,19,31,151] .L)) (.B 33554167 (.W 33554433 [5,7,13,19,31,151] .L) (.W 33554433 [5,7,13,19,31,151] .L))))) (.B 12482321 (.W 16777217 [3] .L) (.B 13838207 (.W 16777217 [3,5,113] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L)) (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L)))) (.B 15378431 (.W 16777217 [3,5,11,113] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,7,31] .L) (.W 33554433 [3,5,7,31] .L)) (.B 33554167 (.W 33554433 [3,5,7,31] .L) (.W 33554433 [3,5,7,31] .L)))) (.W 16777217 [3,5,11,13,23,113] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,7,13,19,31,59,499] .L) (.W 33554433 [3,5,7,13,19,31,59,499] .L)) (.B 33554167 (.W 33554433 [3,5,7,11,13,19,31,59,499] .L) (.W 33554433 [3,5,7,11,13,19,31,59,499] .L)))))))))) (by decide +kernel)
private theorem p212 : G l176 l175 4194305 := B 6291437 (by decide) p210 p211
private theorem p213 : G l176 l175 2097153 := W [3,5,11,13,17,41,113,347] (by decide +kernel) p212
private theorem p214 : G l141 l179 2097153 := L (.W 4194305 [3,5,11,13,17,41,113,347] (.B 6291437 (.W 8388609 [3,5,7,11,47] (.B 10172191 (.W 16777217 [3,71] .L) (.W 16777217 [3,5,11,71,113] .L))) (.B 7629143 (.W 8388609 [3,5,7,47] (.W 16777217 [3,71] .L)) (.W 8388609 [3,5,7,11,29,47,73,113,1873] (.B 10172191 (.B 13838207 (.W 16777217 [3,71] .L) (.W 16777217 [3,5,11,13,71] .L)) (.B 12482321 (.W 16777217 [3,71] .L) (.B 13838207 (.W 16777217 [3,5,71,113] .L) (.B 15378431 (.W 16777217 [3,5,11,71,113] .L) (.W 16777217 [3,5,11,13,23,71,113] .L))))))))) (by decide +kernel)
private theorem p215 : G l141 l175 2097153 := B 4194271 (by decide) p213 p214
private theorem p216 : G l141 l175 1048577 := W [3,5,7,71,233,659] (by decide +kernel) p215
private theorem p217 : G l141 l138 1048577 := B 1153183 (by decide) p209 p216
private theorem p218 : G l141 l138 524289 := W [3,7,13,17] (by decide +kernel) p217
private theorem p219 : G l182 l180 2097153 := L (.B 4194271 (.W 4194305 [3,5,13,113] (.W 8388609 [3,7,11,47] (.B 10172191 (.W 16777217 [3,13,19] (.B 33548287 (.B 33554167 (.W 33554433 [3,31,151] .L) (.W 33554433 [3,31,151] .L)) (.B 33554167 (.W 33554433 [3,31,151] .L) (.W 33554433 [3,31,151] .L)))) (.W 16777217 [3,5,13,19,113] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L)) (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L))))))) (.W 4194305 [3,5,13,113] (.W 8388609 [3,7,11,47] (.B 10172191 (.W 16777217 [3,13,19,71] .L) (.W 16777217 [3,5,13,19,71,113] .L))))) (by decide +kernel)
private theorem p220 : G l181 l183 2097153 := L (.B 4194271 (.W 4194305 [3,5,11,13,41,113,347] (.B 7629143 (.W 8388609 [3,7,47] (.B 16777183 (.W 16777217 [3,13] .L) (.W 16777217 [3,13] .L))) (.W 8388609 [3,5,7,11,19,23,29,47,73] (.B 10172191 (.B 16777183 (.W 16777217 [3,5,11,13] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,17,19,31,151] .L) (.W 33554433 [3,5,17,19,31,151] .L)) (.B 33554167 (.W 33554433 [3,5,17,19,31,151] .L) (.W 33554433 [3,5,17,19,31,151] .L)))) (.W 16777217 [3,5,11,13,47] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,17,19,31,151] .L) (.W 33554433 [3,5,17,19,31,151] .L)) (.B 33554167 (.W 33554433 [3,5,17,19,31,151] .L) (.W 33554433 [3,5,17,19,31,151] .L))))) (.B 12482321 (.B 16777183 (.W 16777217 [3,13] .L) (.W 16777217 [3,13] .L)) (.B 15378431 (.B 16777183 (.W 16777217 [3,5,13,113] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L)) (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L)))) (.W 16777217 [3,5,13,113] .L)) (.B 16777183 (.W 16777217 [3,5,11,13,23,113] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,17,19,31,499] .L) (.W 33554433 [3,5,17,19,31,499] .L)) (.B 33554167 (.W 33554433 [3,5,11,17,19,31,499] .L) (.W 33554433 [3,5,11,17,19,31,499] .L)))) (.W 16777217 [3,5,11,13,23,47,113] (.B 33548287 (.B 33554167 (.W 33554433 [3,5,17,19,31,499] .L) (.W 33554433 [3,5,17,19,31,499] .L)) (.B 33554167 (.W 33554433 [3,5,11,17,19,31,499] .L) (.W 33554433 [3,5,11,17,19,31,499] .L))))))))))) (.W 4194305 [3,5,11,13,41,113,347] (.B 7629143 (.W 8388609 [3,7,47] (.B 16777183 (.W 16777217 [3,13,71] .L) (.W 16777217 [3,13,71] .L))) (.W 8388609 [3,5,7,11,19,23,29,47,73,1873] (.B 10172191 (.B 16777183 (.W 16777217 [3,5,11,13,71] .L) (.W 16777217 [3,5,11,13,47,71] .L)) (.B 12482321 (.B 16777183 (.W 16777217 [3,13,71] .L) (.W 16777217 [3,13,71] .L)) (.B 15378431 (.B 16777183 (.W 16777217 [3,5,13,71,113] .L) (.W 16777217 [3,5,13,71,113] .L)) (.B 16777183 (.W 16777217 [3,5,11,13,23,71,113] .L) (.W 16777217 [3,5,11,13,23,47,71,113] .L))))))))) (by decide +kernel)
private theorem p221 : G l181 l180 2097153 := B 3145721 (by decide) p219 p220
private theorem p222 : G l181 l180 1048577 := W [3,5,7,71,233,659] (by decide +kernel) p221
private theorem p223 : G l140 l184 1048577 := L (.W 2097153 [3,5,7,71,233,659] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,13,113] (.W 8388609 [3,5,7,11,47] (.B 10172191 (.W 16777217 [3,19] .L) (.W 16777217 [3,5,11,19,113] .L)))) (.W 4194305 [3,5,13,113] (.W 8388609 [3,5,7,11,47] (.B 10172191 .L (.W 16777217 [3,5,11,19,71,113] .L))))) (.B 4194271 (.W 4194305 [3,5,11,13,17,41,113,347] (.B 7629143 (.W 8388609 [3,5,7,47] .L) (.W 8388609 [3,5,7,11,23,29,47,73,113] (.B 10172191 (.B 13838207 .L (.B 16777183 (.W 16777217 [3,11,13] .L) (.W 16777217 [3,11,13,47] .L))) (.B 12482321 .L (.B 13838207 (.B 16777183 (.W 16777217 [3,5,113] .L) (.W 16777217 [3,5,113] .L)) (.B 15378431 (.B 16777183 (.W 16777217 [3,5,11,113] .L) (.W 16777217 [3,5,11,113] .L)) (.B 16777183 (.W 16777217 [3,5,11,13,23,113] .L) (.W 16777217 [3,5,11,13,23,47,113] .L))))))))) (.W 4194305 [3,5,11,13,17,41,113,347] (.B 7629143 (.W 8388609 [3,5,7,47] .L) (.W 8388609 [3,5,7,11,23,29,47,73,113,1873] .L)))))) (by decide +kernel)
private theorem p224 : G l140 l180 1048577 := B 1153183 (by decide) p222 p223
private theorem p225 : G l140 l180 524289 := W [3,7,13,17] (by decide +kernel) p224
private theorem p226 : G l140 l138 524289 := B 1048573 (by decide) p218 p225
private theorem p227 : G l140 l138 262145 := W [3,5,7,19] (by decide +kernel) p226
private theorem p228 : G l139 l185 262145 := L (.W 524289 [3,5,7,19] (.W 1048577 [3,7,13,17] (.B 1153183 (.W 2097153 [3,5,7,71,233,659] (.B 4194271 (.W 4194305 [3,5,11,13,41,113,347] (.B 7629143 (.W 8388609 [3,7,47] .L) (.W 8388609 [3,5,7,11,19,29,47,73] .L))) (.W 4194305 [3,5,11,13,41,113,347] (.B 7629143 .L (.W 8388609 [3,5,7,11,19,29,47,73,1873] .L))))) (.W 2097153 [3,5,7,71,233,659] (.B 4194271 (.W 4194305 [3,5,11,13,17,41,113,347] .L) (.W 4194305 [3,5,11,13,17,41,113,347] .L)))))) (by decide +kernel)
private theorem p229 : G l139 l138 262145 := B 524287 (by decide) p227 p228
private theorem p230 : G l139 l138 131073 := W [3,5,11] (by decide +kernel) p229
private theorem p231 : G l139 l138 65537 := W [3,5,7] (by decide +kernel) p230
private theorem p232 : G l136 l186 65537 := L (.W 131073 [3,5,7] (.W 262145 [3,5] (.B 524287 (.W 524289 [3,5,7,19] (.B 1048573 (.W 1048577 [3,7,17] (.B 1153183 (.W 2097153 [3,5,7,71,233,659] .L) (.W 2097153 [3,5,7,71,233,659] .L))) (.W 1048577 [3,7,17] (.B 1153183 (.W 2097153 [3,5,7,71,233,659] .L) (.W 2097153 [3,5,7,71,233,659] .L))))) (.W 524289 [3,5,7,19] (.W 1048577 [3,7,17] (.B 1153183 (.W 2097153 [3,5,7,71,233,659] .L) (.W 2097153 [3,5,7,71,233,659] .L))))))) (by decide +kernel)
private theorem p233 : G l136 l138 65537 := B 131071 (by decide) p231 p232
private theorem p234 : G l136 l135 65537 := B 72073 (by decide) p165 p233
private theorem p235 : G l136 l135 32769 := W [3,7] (by decide +kernel) p234
private theorem p236 : G l188 l187 32769 := L (.W 65537 [3,5] (.B 75181 .U (.B 131071 (.W 131073 [3,5,7] (.W 262145 [3,11,23] (.B 524287 (.W 524289 [3,7,19] (.B 1048573 (.W 1048577 [3,5,13] (.W 2097153 [3,5,7,59,71,211,233,241,659] (.B 4194271 (.W 4194305 [3,5,7,13,41,113,139] (.B 4811647 (.B 6291437 (.W 8388609 [3,7,11,47] (.W 16777217 [3,5,7,11,37] .L)) (.W 8388609 [3,5,7,11,29,47] (.B 15378431 (.W 16777217 [3,5,7,37] .L) (.W 16777217 [3,5,7,11,13,17,31,37] .L)))) (.B 6291437 (.W 8388609 [3,7,11,47] .L) (.W 8388609 [3,5,7,11,29,47,107] (.B 14434943 .L (.B 15378431 .L (.W 16777217 [3,5,7,11,13,17,31] .L))))))) (.W 4194305 [3,5,7,11,13,41,113,139] (.B 4811647 (.B 6291437 (.W 8388609 [3,7,11,47] .L) (.W 8388609 [3,5,7,11,29,47,1873] (.B 15378431 .L (.W 16777217 [3,5,7,11,13,17,31,37,71] .L)))) (.B 6291437 (.W 8388609 [3,7,11,47] .L) (.W 8388609 [3,5,7,11,29,47,107,1873] .L))))))) (.W 1048577 [3,5,13] (.W 2097153 [3,5,7,59,71,211,233,241,659] (.B 3145721 (.B 4194271 (.W 4194305 [3,7,139] (.B 4811647 (.W 8388609 [3,7,11,47] .L) (.W 8388609 [3,7,11,47] .L))) (.W 4194305 [3,7,139] (.B 4811647 (.W 8388609 [3,7,11,47] .L) (.W 8388609 [3,7,11,47] .L)))) (.B 4194271 (.W 4194305 [3,5,7,13,41,113,139] (.B 4811647 (.W 8388609 [3,5,7,11,23,29,47] .L) (.W 8388609 [3,5,7,11,23,29,47,107] .L))) (.W 4194305 [3,5,7,11,13,41,113,139] (.B 4811647 (.W 8388609 [3,5,7,11,23,29,47,1873] .L) (.W 8388609 [3,5,7,11,23,29,47,107,1873] .L))))))))) (.W 524289 [3,7,19] (.W 1048577 [3,5,13] (.W 2097153 [3,5,7,59,71,211,233,241,659] (.B 4194271 (.W 4194305 [3,5,7,13,41,113,139] .L) (.W 4194305 [3,5,7,11,13,41,113,139] .L)))))))) (.W 131073 [3,5,7] (.W 262145 [3,23] (.B 524287 (.W 524289 [3,7,19] (.B 1048573 (.W 1048577 [3,5] (.W 2097153 [3,5,7,59,71,211,233,241,659] .L)) (.W 1048577 [3,5] (.W 2097153 [3,5,7,59,71,211,233,241,659] .L)))) (.W 524289 [3,7,19] (.W 1048577 [3,5] (.W 2097153 [3,5,7,59,71,211,233,241,659] .L))))))))) (by decide +kernel)
private theorem p237 : G l133 l189 32769 := L (.W 65537 [3,5,7] (.B 131071 (.W 131073 [3,5,7] (.B 185221 (.W 262145 [3,5,11,23] (.B 370441 (.B 524287 (.W 524289 [3,11,19] (.B 1048573 (.W 1048577 [3,5,13,17,179] .L) (.W 1048577 [3,5,13,17,179] .L))) (.W 524289 [3,11,19] (.W 1048577 [3,5,13,17,179] .L))) (.B 524287 (.W 524289 [3,11,19] (.B 1048573 (.W 1048577 [3,5,13,17] .L) (.W 1048577 [3,5,13,17] .L))) (.W 524289 [3,11,19] (.W 1048577 [3,5,13,17] .L))))) (.W 262145 [3,5,7,11,23] (.B 524287 (.W 524289 [3,7,11,19,47] (.B 1048573 (.W 1048577 [3,5,7,13,17,29] .L) (.W 1048577 [3,5,7,13,17,29] .L))) (.W 524289 [3,7,11,19,47] (.W 1048577 [3,5,7,13,17,29] .L)))))) (.W 131073 [3,5,7] (.B 185221 (.W 262145 [3,5,23] (.B 370441 (.B 524287 (.W 524289 [3,11,19] (.B 1048573 (.W 1048577 [3,5,17,179] .L) (.W 1048577 [3,5,17,179] .L))) (.W 524289 [3,11,19] .L)) (.B 524287 (.W 524289 [3,11,19] .L) (.W 524289 [3,11,19] .L)))) (.W 262145 [3,5,7,23] (.B 524287 (.W 524289 [3,7,11,19,47] .L) (.W 524289 [3,7,11,19,47] .L))))))) (by decide +kernel)
private theorem p238 : G l133 l187 32769 := B 37591 (by decide) p236 p237
private theorem p239 : G l133 l135 32769 := B 36037 (by decide) p235 p238
private theorem p240 : G l133 l135 16385 := W [3,7,19,181] (by decide +kernel) p239
private theorem p241 : G l133 l132 16385 := B 20023 (by decide) p164 p240
private theorem p242 : G l133 l132 8193 := W [3,5] (by decide +kernel) p241
private theorem p243 : G l195 l190 131073 := L .U (by decide +kernel)
private theorem p244 : G l197 l196 131073 := L .U (by decide +kernel)
private theorem p245 : G l199 l198 262145 := L .U (by decide +kernel)
private theorem p246 : G l202 l200 1048577 := L .U (by decide +kernel)
private theorem p247 : G l204 l203 2097153 := L .U (by decide +kernel)
private theorem p248 : G l207 l205 4194305 := L .U (by decide +kernel)
private theorem p249 : G l209 l208 4194305 := L .U (by decide +kernel)
private theorem p250 : G l211 l210 8388609 := L .U (by decide +kernel)
private theorem p251 : G l213 l212 16777217 := L (.B 33554167 (.W 33554433 [3,11,29,31] (.B 41007103 (.W 67108865 [3,5,17] (.W 134217729 [3,5,7,71] (.W 268435457 [3,5,7,41] (.W 536870913 [3,5,7,233,307] (.B 1073733343 (.W 1073741825 [3,5,7] (.B 1771265983 (.B 2147483647 (.W 2147483649 [3,5] (.B 4260888607 (.W 4294967297 [3,5,9241] .L) (.B 4261412863 (.W 4294967297 [3,5,9241] .L) (.W 4294967297 [3,5,9241] .L)))) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] (.B 4260888607 .L (.B 4261412863 (.W 4294967297 [3,9241] .L) (.W 4294967297 [3,9241] .L)))) (.W 2147483649 [3,5] .L)))) (.W 1073741825 [3,5,7] (.B 1771265983 (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L))))))))) (.W 67108865 [3,5,17] (.W 134217729 [3,5,7,23,71] (.W 268435457 [3,5,7,41] (.W 536870913 [3,5,7,233,353] .L)))))) (.W 33554433 [3,11,29,31] (.B 41007103 (.W 67108865 [3,5] (.W 134217729 [3,5,7,71,229] (.W 268435457 [3,7,41] (.W 536870913 [3,5,7,233,307] .L)))) (.W 67108865 [3,5] (.W 134217729 [3,5,7,23,71,229] (.W 268435457 [3,5,7,41] .L)))))) (by decide +kernel)
private theorem p252 : G l215 l214 16777217 := L (.B 33554167 (.W 33554433 [3,11,29,31] (.W 67108865 [3,5,17] (.B 123021307 (.W 134217729 [3,5,7] (.W 268435457 [3,5,7,41,173,239] (.B 292904671 (.W 536870913 [3,7,233] .L) (.W 536870913 [3,7,233] .L)))) (.W 134217729 [3,5,7] (.W 268435457 [3,5,7,41,173] (.B 292904671 (.W 536870913 [3,7,11,233] .L) (.W 536870913 [3,7,11,233] .L))))))) (.W 33554433 [3,11,29,31] (.W 67108865 [3,5] (.B 123021307 (.W 134217729 [3,5,7,229] (.W 268435457 [3,7,41,173,239] .L)) (.W 134217729 [3,5,7,229] (.W 268435457 [3,7,41,173] .L)))))) (by decide +kernel)
private theorem p253 : G l206 l216 16777217 := L (.B 33554167 (.W 33554433 [3,5,7,11,19,29,31,113] (.B 41007103 (.B 49938431 (.W 67108865 [3,5,17] (.W 134217729 [3,5,7] (.W 268435457 [3,5,13,173] (.W 536870913 [3,7,233,307] (.B 1073733343 (.W 1073741825 [3,5] .L) (.W 1073741825 [3,5] .L)))))) (.W 67108865 [3,5,13,17,7669] (.B 109839251 (.W 134217729 [3,5,7] (.W 268435457 [3,5] (.B 439357003 (.W 536870913 [3,7,233,307] .L) (.W 536870913 [3,7,233,307] .L)))) (.W 134217729 [3,5,7,19,17291] (.B 201325001 (.W 268435457 [3,7,41,173] (.B 292904671 (.W 536870913 [3,7,233,307] .L) (.W 536870913 [3,7,233,307] .L))) (.B 246042617 (.W 268435457 [3,5,7,41,173] (.B 292904671 (.W 536870913 [3,7,233] .L) (.W 536870913 [3,7,233] .L))) (.W 268435457 [3,5,7,11,41,109,173,1223,1319] (.B 292904671 (.B 402603647 (.W 536870913 [3,233,307] .L) (.W 536870913 [3,5,7,47,233,307] .L)) (.B 402603647 (.W 536870913 [3,233,307] .L) (.B 442816511 (.W 536870913 [3,7,233,307] .L) (.W 536870913 [3,5,7,19,47,233,307] .L))))))))))) (.B 49938431 (.W 67108865 [3,5,17] (.W 134217729 [3,5,7] (.W 268435457 [3,5,13,173] (.W 536870913 [3,7,233] .L)))) (.W 67108865 [3,5,13,17,31,7669] (.B 109839251 (.W 134217729 [3,5,7] (.W 268435457 [3,5] .L)) (.W 134217729 [3,5,7,19,23,61,17291] (.B 201325001 (.W 268435457 [3,5,7,41,173] .L) (.W 268435457 [3,5,7,11,41,109,173,839,1223,1319] .L)))))))) (.W 33554433 [3,5,7,11,19,29,31,113] (.B 41007103 (.B 49938431 (.W 67108865 [3,5] (.W 134217729 [3,5,7,229] (.W 268435457 [3,13,173] .L))) (.W 67108865 [3,5,13,2707,7669] (.B 109839251 (.W 134217729 [5,7,229] (.W 268435457 [3] .L)) (.W 134217729 [3,5,7,19,41,229,17291] (.B 246042617 (.W 268435457 [3,7,41,173] .L) (.W 268435457 [3,5,7,11,13,41,109,173,1223,1319] .L)))))) (.B 49938431 (.W 67108865 [3,5] (.W 134217729 [3,5,7,229] (.W 268435457 [3,5,13,173] .L))) (.W 67108865 [3,5,13,31,2707,7669] (.B 109839251 (.W 134217729 [3,5,7,229] .L) (.W 134217729 [3,5,7,19,23,41,61,229,17291] (.W 268435457 [3,5,7,11,13,41,109,173,839,1223,1319] .L)))))))) (by decide +kernel)
private theorem p254 : G l206 l214 16777217 := B 30755327 (by decide) p252 p253
private theorem p255 : G l206 l212 16777217 := B 27676031 (by decide) p251 p254
private theorem p256 : G l206 l212 8388609 := W [3,5,7,11,19,23,113] (by decide +kernel) p255
private theorem p257 : G l206 l210 8388609 := B 9225343 (by decide) p250 p256
private theorem p258 : G l206 l210 4194305 := W [3,5,7,23,47,73,359] (by decide +kernel) p257
private theorem p259 : G l206 l208 4194305 := B 6290681 (by decide) p249 p258
private theorem p260 : G l206 l205 4194305 := B 5085841 (by decide) p248 p259
private theorem p261 : G l206 l205 2097153 := W [3,5,11,13,229] (by decide +kernel) p260
private theorem p262 : G l219 l217 4194305 := L .U (by decide +kernel)
private theorem p263 : G l222 l220 33554433 := L (.B 55352057 .U (.B 67108351 .U (.W 67108865 [3,5,97,7669] (.W 134217729 [3,5,7,17291] (.W 268435457 [3,5,11,883,1223,1319] (.B 402603647 (.W 536870913 [3,5,233] (.W 1073741825 [3,8941] (.B 1180843903 (.B 2147483647 (.W 2147483649 [3,53,137] (.W 4294967297 [3,5,13,9241] .L)) (.W 2147483649 [3,53,137] (.W 4294967297 [3,5,13] .L))) (.B 2147483647 (.W 2147483649 [3,53,137] (.W 4294967297 [3,13,9241] .L)) (.W 2147483649 [3,53,137] (.W 4294967297 [3,13] .L)))))) (.B 402650111 (.W 536870913 [5,7,233] (.W 1073741825 [3] (.B 1180843903 (.B 2147483647 (.W 2147483649 [5,31,53] (.W 4294967297 [3,5,9241] .L)) (.W 2147483649 [5,31,53] (.W 4294967297 [3,5] .L))) (.B 2147483647 (.W 2147483649 [5,31,53] (.W 4294967297 [3,9241] .L)) (.W 2147483649 [5,31,53] (.W 4294967297 [3] .L)))))) (.W 536870913 [3,5,7,29,47,233,41669] (.B 885632927 (.W 1073741825 [3,8941] (.B 2147483647 (.W 2147483649 [3,5,53] (.W 4294967297 [3,11,13,9241] .L)) (.W 2147483649 [3,5,53] .L))) (.W 1073741825 [3,5,7,47,8941,51349] (.B 1180843903 (.B 2147483647 (.W 2147483649 [3,5,53,1823,3929] (.B 3905925791 (.W 4294967297 [3,5,13,9241] .L) (.W 4294967297 [3,5,11,13,431,9241] .L))) (.W 2147483649 [3,5,53,1823,3929] .L)) (.B 2147483647 (.W 2147483649 [3,5,53,1823,3929] (.B 3905925791 .L (.W 4294967297 [3,5,11,13,107,431,9241] .L))) (.W 2147483649 [3,5,53,1823,3929] .L))))))))))))) (by decide +kernel)
private theorem p264 : G l224 l223 33554433 := L (.B 67108351 .U (.W 67108865 [3] (.W 134217729 [3,5,7] (.B 162746911 (.W 268435457 [3,11,83] (.W 536870913 [3,7,233,281] (.B 885632911 (.W 1073741825 [3,8941] (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,5,13] (.W 4294967297 [3,7,13,9241] .L)) (.W 2147483649 [3,5,13] .L)) (.B 2147483647 (.W 2147483649 [3,5,13] .L) (.W 2147483649 [3,5,13] .L)))) (.W 1073741825 [3,8941] (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L))))))) (.W 268435457 [3,11,83] (.W 536870913 [3,7,233] (.B 885632911 (.W 1073741825 [3,17,8941] .L) (.W 1073741825 [3,17,8941] .L)))))))) (by decide +kernel)
private theorem p265 : G l226 l225 33554433 := L (.B 67108351 (.W 67108865 [3] (.W 134217729 [3,5,7,31] (.W 268435457 [3,641] (.B 536866807 .U (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5] (.B 1180843903 (.B 2147483647 .U (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,89] (.B 8588877823 (.W 8589934593 [3,7,761] (.W 17179869185 [3,5,7] (.W 34359738369 [3,11,31] (.W 68719476737 [3,5,7,11] (.W 137438953473 [3,7,223] (.W 274877906945 [3,5,11] .L)))))) (.W 8589934593 [3,7,761] (.W 17179869185 [3,5,7] (.W 34359738369 [3,5,11,31] (.W 68719476737 [3,5,11] .L)))))))) (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,89,9241] (.B 8588877823 (.W 8589934593 [3,5,7,761] (.W 17179869185 [3,5] (.W 34359738369 [3,11,31] .L))) (.W 8589934593 [3,5,7,761] (.W 17179869185 [3,5] (.W 34359738369 [3,5,11,31] .L)))))) (.W 2147483649 [3,5,7] (.W 4294967297 [3,89] (.B 8588877823 (.W 8589934593 [3,5,7,761] (.W 17179869185 [3,5] .L)) (.W 8589934593 [3,5,7,761] (.W 17179869185 [3,5] .L))))))))))))) (.W 67108865 [3] (.W 134217729 [3,5,7] (.W 268435457 [3,11,641] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,8941] .L)))))) (by decide +kernel)
private theorem p266 : G l230 l227 268435457 := L (.B 536866807 (.W 536870913 [5,233,281] (.W 1073741825 [3,29] (.B 1180843903 (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,137] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,137] (.W 4294967297 [3,5,7] .L))) (.B 2147483647 (.W 2147483649 [3,137] (.W 4294967297 [3,5,9241] .L)) (.W 2147483649 [3,137] .L))) (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,137] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,137] .L)) (.B 2147483647 (.W 2147483649 [3,137] (.W 4294967297 [3,5,9241] .L)) (.W 2147483649 [3,137] .L)))))) (.W 536870913 [5,233,281] (.W 1073741825 [3] (.B 1180843903 (.B 1301975287 (.B 2147483647 (.W 2147483649 [7,137] .L) (.W 2147483649 [7,137] .L)) (.B 2147483647 (.W 2147483649 [7,137] .L) (.W 2147483649 [7,137] .L))) (.B 1301975287 (.B 2147483647 (.W 2147483649 [7,137] .L) (.W 2147483649 [7,137] .L)) (.B 2147483647 (.W 2147483649 [7,137] .L) (.W 2147483649 [7,137] .L))))))) (by decide +kernel)
private theorem p267 : G l229 l231 268435457 := L (.B 536866807 (.W 536870913 [5,7,47,233,281,41669] (.B 885632927 (.W 1073741825 [3,29] (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)))) (.W 1073741825 [3,5,29,51349] (.B 1180843903 (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,5,3929] (.W 4294967297 [3,5,7,11,431,691,9241] .L)) (.W 2147483649 [3,5,3929] .L)) (.B 2147483647 (.W 2147483649 [3,5,433,3929] .L) (.W 2147483649 [3,5,433,3929] .L))) (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,5,3929] .L) (.W 2147483649 [3,5,3929] .L)) (.B 2147483647 (.W 2147483649 [3,5,433,3929] .L) (.W 2147483649 [3,5,433,3929] .L))))))) (.W 536870913 [5,7,47,233,281,41669] (.B 805300211 (.W 1073741825 [3] (.B 1180843903 (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L))) (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L))))) (.B 885632927 (.W 1073741825 [3] (.B 1301975287 (.B 2147483647 (.W 2147483649 [3,5,7] .L) (.W 2147483649 [3,5,7] .L)) (.B 2147483647 (.W 2147483649 [3,5,7] .L) (.W 2147483649 [3,5,7] .L)))) (.W 1073741825 [3,5,51349] (.B 1180843903 (.B 1301975287 (.B 2147483647 (.W 2147483649 [5,7,71,3929] .L) (.W 2147483649 [5,7,71,3929] .L)) (.B 2147483647 (.W 2147483649 [5,7,71,433,3929] .L) (.W 2147483649 [5,7,71,433,3929] .L))) (.B 1301975287 (.B 2147483647 (.W 2147483649 [5,7,71,3929] .L) (.W 2147483649 [5,7,71,3929] .L)) (.B 2147483647 (.W 2147483649 [5,7,71,433,3929] .L) (.W 2147483649 [5,7,71,433,3929] .L))))))))) (by decide +kernel)
private theorem p268 : G l229 l227 268435457 := B 402603647 (by decide) p266 p267
private theorem p269 : G l229 l227 134217729 := W [3,11,1223,1319] (by decide +kernel) p268
private theorem p270 : G l228 l232 134217729 := L (.W 268435457 [3,11,23,1223,1319] (.B 402603647 (.B 536866807 (.W 536870913 [3,5,233] (.W 1073741825 [3,17,29] .L)) (.W 536870913 [3,5,233] (.W 1073741825 [3,17] .L))) (.B 536866807 (.W 536870913 [3,5,7,47,233,41669] (.B 885632927 (.W 1073741825 [3,17,29] .L) (.W 1073741825 [3,5,7,17,29,51349] .L))) (.W 536870913 [3,5,7,47,233,41669] (.B 805300211 (.W 1073741825 [3,17] .L) (.B 885632927 (.W 1073741825 [3,17] .L) (.W 1073741825 [3,5,7,17,51349] .L))))))) (by decide +kernel)
private theorem p271 : G l228 l227 134217729 := B 162746911 (by decide) p269 p270
private theorem p272 : G l228 l227 67108865 := W [3,5,7,31,17291] (by decide +kernel) p271
private theorem p273 : G l228 l227 33554433 := W [3,5,7669] (by decide +kernel) p272
private theorem p274 : G l221 l233 33554433 := L (.W 67108865 [3,5,97,7669] (.W 134217729 [3,5,7,17291] (.B 162746911 (.W 268435457 [3,5,11,1223,1319] (.B 402603647 (.W 536870913 [3,5,233,281] .L) (.B 402650111 (.W 536870913 [5,7,233,281] .L) (.W 536870913 [3,5,7,47,233,281,41669] .L)))) (.W 268435457 [3,5,11,23,1223,1319] (.B 402603647 (.W 536870913 [3,5,233] .L) (.B 402650111 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,47,233,41669] .L))))))) (by decide +kernel)
private theorem p275 : G l221 l227 33554433 := B 67108351 (by decide) p273 p274
private theorem p276 : G l221 l225 33554433 := B 61030091 (by decide) p265 p275
private theorem p277 : G l221 l223 33554433 := B 55352057 (by decide) p264 p276
private theorem p278 : G l221 l220 33554433 := B 40686727 (by decide) p263 p277
private theorem p279 : G l221 l220 16777217 := W [3,5,19,29,31,113,233] (by decide +kernel) p278
private theorem p280 : G l221 l220 8388609 := W [3,5,11,13,19,71] (by decide +kernel) p279
private theorem p281 : G l218 l234 8388609 := L (.W 16777217 [3,5,11,13,19,71] (.B 27676031 (.W 33554433 [3,29,31] (.B 40686727 (.B 67108351 (.W 67108865 [3] (.W 134217729 [5,7,31,71] (.W 268435457 [3] .L))) (.W 67108865 [3] (.W 134217729 [3,5,7,71] (.W 268435457 [3,11] .L)))) (.B 67108351 (.W 67108865 [3] (.W 134217729 [3,5,7,31,71] .L)) (.W 67108865 [3] (.W 134217729 [3,5,7,71] .L))))) (.W 33554433 [3,5,19,29,31,113,233] (.B 40686727 (.B 67108351 (.W 67108865 [3,5,13,7669] (.W 134217729 [3,5,7,19,31,17291] (.W 268435457 [3,5,173,883,1223,1319] .L))) (.W 67108865 [3,5,13,97,7669] (.W 134217729 [3,5,7,19,17291] .L))) (.B 61030091 (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,31] .L)) (.W 67108865 [3,5] (.W 134217729 [3,5,7] .L))) (.B 67108351 (.W 67108865 [3,5,13,7669] (.W 134217729 [3,5,7,19,31,17291] .L)) (.W 67108865 [3,5,13,97,7669] (.W 134217729 [3,5,7,19,17291] .L)))))))) (by decide +kernel)
private theorem p282 : G l218 l220 8388609 := B 9225343 (by decide) p280 p281
private theorem p283 : G l218 l220 4194305 := W [3,5,47,359,1873] (by decide +kernel) p282
private theorem p284 : G l218 l217 4194305 := B 6290681 (by decide) p262 p283
private theorem p285 : G l236 l235 4194305 := L (.W 8388609 [3,47] (.B 9225343 (.W 16777217 [3,5,71,113] (.B 33292033 (.W 33554433 [3,5,31,227] (.B 41007103 (.W 67108865 [3,5] (.W 134217729 [3,5,7] (.W 268435457 [3,17] (.W 536870913 [3,5,71,233,307] (.W 1073741825 [3,5] .L))))) (.W 67108865 [3,5] (.W 134217729 [3,5,7] (.W 268435457 [3,5,17] (.W 536870913 [3,5,71,233] .L)))))) (.W 33554433 [3,5,11,31,227] (.B 41007103 (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,31] (.W 268435457 [3,7] (.B 536866807 (.W 536870913 [3,5,71,233,307] .L) (.W 536870913 [3,5,71,233,307] .L))))) (.W 67108865 [3,5] (.W 134217729 [3,5,7] (.W 268435457 [3,7,11] (.W 536870913 [3,5,13,71,233,307] .L))))) (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,23,31] (.W 268435457 [3,5,7] .L))) (.W 67108865 [3,5] (.W 134217729 [3,5,7,23] (.W 268435457 [3,5,7,11] .L)))))))) (.W 16777217 [3,5,71,113] (.B 33292033 (.W 33554433 [3,31,227] (.B 41007103 (.W 67108865 [3,5] (.W 134217729 [3,5,7] .L)) (.W 67108865 [3,5] (.W 134217729 [3,5,7] .L)))) (.W 33554433 [3,11,31,227] (.B 41007103 (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,31] .L)) (.W 67108865 [3,5] (.W 134217729 [3,5,7] .L))) (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,23,31] .L)) (.W 67108865 [3,5] (.W 134217729 [3,5,7,23] .L))))))))) (by decide +kernel)
private theorem p286 : G l238 l237 8388609 := L (.W 16777217 [3,5,7,11,19,23,71,113] (.B 30755327 (.B 33292033 (.W 33554433 [5,29,31] (.W 67108865 [3,5] (.B 123021307 (.W 134217729 [3,5,7] .L) (.W 134217729 [3,5,7] .L)))) (.W 33554433 [3,5,29,31] (.B 67108351 (.W 67108865 [3,5] (.B 123021307 (.W 134217729 [3,5,7,31] .L) (.W 134217729 [3,5,7,31] .L))) (.W 67108865 [3,5] (.B 123021307 (.W 134217729 [3,5,7] .L) (.W 134217729 [3,5,7] .L)))))) (.B 33292033 (.W 33554433 [3,5,19,29,31,113] (.B 41007103 (.B 55352057 (.W 67108865 [3,5] (.W 134217729 [3,5,7] .L)) (.W 67108865 [3,5,7669] (.W 134217729 [3,5,7,17291] .L))) (.B 55352057 (.W 67108865 [3,5] .L) (.W 67108865 [3,5,7669] (.W 134217729 [3,5,7,17291] .L))))) (.W 33554433 [3,5,7,11,19,29,31,113,233] (.B 41007103 (.B 49938431 (.B 67108351 (.W 67108865 [3] (.W 134217729 [3,5,7,31] .L)) (.W 67108865 [3] (.W 134217729 [3,5,7] .L))) (.B 55352057 (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,31] .L)) (.W 67108865 [3,5] (.W 134217729 [3,5,7] .L))) (.B 67108351 (.W 67108865 [3,5,7669] (.W 134217729 [3,5,7,19,31,17291] .L)) (.W 67108865 [3,5,97,7669] (.W 134217729 [3,5,7,13,19,17291] .L))))) (.B 49938431 (.B 67108351 (.W 67108865 [3] (.W 134217729 [3,5,7,31] .L)) (.W 67108865 [3] .L)) (.B 55352057 (.B 67108351 (.W 67108865 [3,5] (.W 134217729 [3,5,7,23,31] .L)) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5,31,7669] (.W 134217729 [3,5,7,19,23,31,61,17291] .L)) (.W 67108865 [3,5,31,97,7669] (.W 134217729 [3,5,7,13,19,23,61,17291] .L)))))))))) (by decide +kernel)
private theorem p287 : G l201 l239 8388609 := L (.W 16777217 [3,5,7,11,19,23,71,113] (.B 27676031 (.B 33292033 (.W 33554433 [3,29,31] (.B 41007103 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))) (.W 33554433 [3,11,29,31] (.B 41007103 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L))))) (.B 30755327 (.B 33292033 (.W 33554433 [3,29,31] (.W 67108865 [3,5] .L)) (.W 33554433 [3,11,29,31] (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)))) (.B 33292033 (.W 33554433 [3,19,29,31,113] (.B 41007103 (.W 67108865 [3,5,13,7669] .L) (.W 67108865 [3,5,13,7669] .L))) (.W 33554433 [3,5,7,11,19,29,31,113,233] (.B 41007103 (.B 49938431 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5,13,7669] .L) (.W 67108865 [3,5,13,97,7669] .L))) (.B 49938431 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5,13,31,7669] .L) (.W 67108865 [3,5,13,31,97,7669] .L))))))))) (by decide +kernel)
private theorem p288 : G l201 l237 8388609 := B 9225343 (by decide) p286 p287
private theorem p289 : G l201 l237 4194305 := W [3,5,23,47,73,359,1873] (by decide +kernel) p288
private theorem p290 : G l201 l235 4194305 := B 6290681 (by decide) p285 p289
private theorem p291 : G l201 l217 4194305 := B 5085841 (by decide) p284 p290
private theorem p292 : G l201 l217 2097153 := W [3,5,11,13,229] (by decide +kernel) p291
private theorem p293 : G l201 l205 2097153 := B 4194271 (by decide) p261 p292
private theorem p294 : G l201 l203 2097153 := B 2562943 (by decide) p247 p293
private theorem p295 : G l201 l203 1048577 := W [3,5,7,71,263] (by decide +kernel) p294
private theorem p296 : G l201 l200 1048577 := B 2096893 (by decide) p246 p295
private theorem p297 : G l201 l200 524289 := W [3,5,7,13,17] (by decide +kernel) p296
private theorem p298 : G l194 l240 2097153 := L (.B 2562943 (.B 4194271 (.W 4194305 [3,5,7,11,13,61,229] (.W 8388609 [3,5,7,13,47,73,359,829] (.B 9225343 (.B 15377657 (.W 16777217 [3,113,1531] (.B 33554167 (.W 33554433 [3,5,31,887] .L) (.W 33554433 [3,5,31,887] .L))) (.W 16777217 [3,5,11,17,23,113,1531] (.B 24966167 (.B 33554167 (.W 33554433 [5,31,2357] .L) (.W 33554433 [5,31,2357] .L)) (.B 33554167 (.W 33554433 [3,5,19,31,787,887,2357] .L) (.W 33554433 [3,5,19,31,787,887,2357] .L))))) (.B 15377657 (.W 16777217 [3,113,1531] (.B 33554167 (.W 33554433 [3,11,31,887] .L) (.W 33554433 [3,11,31,887] .L))) (.W 16777217 [3,5,11,17,23,113,1531] (.B 24966167 (.B 33554167 (.W 33554433 [3,31,2357] .L) (.W 33554433 [3,31,2357] .L)) (.B 27676031 (.B 33554167 (.W 33554433 [3,31,887,2357] .L) (.W 33554433 [3,31,887,2357] .L)) (.B 33554167 (.W 33554433 [3,5,11,19,31,787,887,2357] .L) (.W 33554433 [3,5,11,19,31,787,887,2357] .L))))))))) (.W 4194305 [3,5,7,11,13,61,229] (.W 8388609 [3,5,13,47,73,359,829,1873] (.B 9225343 (.B 15377657 (.W 16777217 [3,71,113,1531] (.B 33292033 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31,887] .L))) (.W 16777217 [3,5,11,17,23,71,113,1531] (.B 24966167 .L (.B 33292033 (.W 33554433 [3,5,19,31,787,2357] .L) (.W 33554433 [3,5,19,31,233,787,887,2357] .L))))) (.B 15377657 (.W 16777217 [3,71,113,1531] .L) (.W 16777217 [3,5,11,17,23,71,113,1531] (.B 24966167 .L (.B 27676031 .L (.B 33292033 .L (.W 33554433 [3,5,11,19,31,233,787,887,2357] .L)))))))))) (.B 4194271 (.W 4194305 [3,5,7,11,13,61,229] (.B 5085841 (.W 8388609 [3,5,7,13,47,359] (.B 9225343 (.W 16777217 [3,5,11,13,1531] (.B 33554167 (.W 33554433 [3,5,19,31,787] .L) (.W 33554433 [3,5,19,31,787] .L))) (.W 16777217 [3,5,11,13,1531] .L))) (.W 8388609 [3,5,7,13,23,47,73,359,829] (.B 9225343 (.W 16777217 [3,5,7,11,17,23,113,1531] (.B 24966167 .L (.B 30755327 .L (.B 33554167 (.W 33554433 [3,5,7,11,19,31,787,887] .L) (.W 33554433 [3,5,7,11,19,31,787,887] .L))))) (.W 16777217 [3,5,7,11,17,23,113,1531] .L))))) (.W 4194305 [3,5,7,11,13,61,229] (.B 5085841 (.W 8388609 [3,5,13,47,359,1873] (.B 9225343 (.W 16777217 [3,5,11,13,71,1531] .L) (.W 16777217 [3,5,11,13,71,1531] .L))) (.W 8388609 [3,5,13,23,47,73,359,829,1873] (.B 9225343 (.W 16777217 [3,5,7,11,17,23,71,113,1531] .L) (.W 16777217 [3,5,7,11,17,23,71,113,1531] .L))))))) (by decide +kernel)
private theorem p299 : G l194 l240 1048577 := W [3,5,7,23,71,263] (by decide +kernel) p298
private theorem p300 : G l194 l240 524289 := W [3,5,7,13,17] (by decide +kernel) p299
private theorem p301 : G l194 l200 524289 := B 1048447 (by decide) p297 p300
private theorem p302 : G l194 l200 262145 := W [3] (by decide +kernel) p301
private theorem p303 : G l194 l198 262145 := B 524287 (by decide) p245 p302
private theorem p304 : G l194 l198 131073 := W [3,5,11] (by decide +kernel) p303
private theorem p305 : G l194 l196 131073 := B 262111 (by decide) p244 p304
private theorem p306 : G l194 l190 131073 := B 160183 (by decide) p243 p305
private theorem p307 : G l194 l190 65537 := W [3] (by decide +kernel) p306
private theorem p308 : G l243 l241 131073 := L .U (by decide +kernel)
private theorem p309 : G l245 l244 262145 := L (.W 524289 [3,5] (.B 1048447 .U (.B 1048573 .U (.W 1048577 [3,7,17] (.B 1281463 .U (.W 2097153 [3,5,7,23,71,263] (.B 3145721 (.W 4194305 [3,5,7] (.W 8388609 [3,5,47] (.B 9225343 (.W 16777217 [3,19,113,1531] (.W 33554433 [3,5,31,79,887] (.W 67108865 [3,5,11] .L))) (.W 16777217 [3,19,113,1531] (.W 33554433 [3,11,31,79,887] .L))))) (.B 3844391 (.W 4194305 [3,5,7] (.W 8388609 [3,5,47] (.B 9225343 (.B 15377563 (.B 16777183 (.W 16777217 [3,113,1531] (.W 33554433 [3,5,31,887] (.W 67108865 [3,5,11] .L))) (.W 16777217 [3,113,1531] (.W 33554433 [3,5,31,887] (.W 67108865 [3,5,11] .L)))) (.B 16777183 (.W 16777217 [3,113,1531] (.W 33554433 [3,5,31,887] (.W 67108865 [3,5,11] .L))) (.W 16777217 [3,113,1531] (.W 33554433 [3,5,31,887] (.W 67108865 [3,5,11] .L))))) (.B 15377563 (.B 16777183 (.W 16777217 [3,113,1531] (.W 33554433 [3,5,11,31,887] (.W 67108865 [3,5,11] .L))) (.W 16777217 [3,113,1531] (.W 33554433 [3,5,11,31,887] .L))) (.B 16777183 (.W 16777217 [3,113,1531] (.W 33554433 [3,5,11,31,887] .L)) (.W 16777217 [3,113,1531] (.W 33554433 [3,11,31,887] .L))))))) (.W 4194305 [3,5,7,11,13,61,229] (.W 8388609 [3,5,13,23,47,73,131,359,829] (.B 9225343 (.B 15377567 (.B 16777183 (.W 16777217 [3,113,1531] (.W 33554433 [3,5,31,887] .L)) (.W 16777217 [3,113,1531] (.W 33554433 [3,5,31,887] .L))) (.B 16777183 (.W 16777217 [3,5,11,17,23,113,1531] (.B 24966167 (.W 33554433 [5,31,79] .L) (.W 33554433 [3,5,19,31,79,787,887] .L))) (.W 16777217 [3,5,11,17,23,47,113,1531] (.B 24966167 (.W 33554433 [3,5,31,79] .L) (.W 33554433 [3,5,19,31,79,787,887] .L))))) (.B 15377567 (.B 16777183 (.W 16777217 [3,113,1531] (.W 33554433 [3,5,11,31,887] .L)) (.W 16777217 [3,113,1531] (.W 33554433 [3,11,31,887] .L))) (.B 16777183 (.W 16777217 [3,5,11,17,23,113,1531] (.B 24966167 (.W 33554433 [3,5,31,79] .L) (.B 27676031 (.W 33554433 [3,5,31,79,887] .L) (.W 33554433 [3,5,11,19,31,79,787,887] .L)))) (.W 16777217 [3,5,11,17,23,47,113,1531] (.B 24966167 .L (.B 27676031 (.W 33554433 [3,31,79,887] .L) (.W 33554433 [3,5,11,19,31,79,787,887] .L))))))))))))))))) (by decide +kernel)
private theorem p310 : G l242 l246 262145 := L (.W 524289 [3,5] (.B 1048447 (.W 1048577 [3,7,17] (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71,263] (.W 4194305 [3,5,11,13,229] (.W 8388609 [3,5,17,47,73,359] (.B 9225343 (.B 12581357 (.W 16777217 [3,7,113] (.W 33554433 [3,5,31] (.W 67108865 [3,5,61] .L))) (.W 16777217 [3,5,7,11,23,113] (.W 33554433 [3,5,19,31,97] (.B 49938431 (.W 67108865 [3,5] .L) (.B 55352057 (.W 67108865 [3,5] .L) (.W 67108865 [3,5,13,7669,10357] .L)))))) (.B 12581357 (.W 16777217 [3,7,113] (.W 33554433 [3,11,31] .L)) (.W 16777217 [3,5,7,11,23,113] (.B 27676031 (.W 33554433 [3,31] .L) (.W 33554433 [3,5,11,19,31,97] .L)))))))) (.W 2097153 [3,5,7,71,263] (.W 4194305 [3,5,11,13,229] (.B 6290681 (.W 8388609 [3,47] (.B 9225343 (.W 16777217 [3,7,113] (.W 33554433 [3,5,31,227] .L)) (.W 16777217 [3,7,113] .L))) (.W 8388609 [3,5,17,47,73,359] (.B 9225343 (.W 16777217 [3,5,7,11,19,23,113] .L) (.W 16777217 [3,5,7,11,19,23,113] .L))))))) (.B 2096893 (.W 2097153 [3,5,7,71,263] (.B 3844391 (.W 4194305 [3,5] (.W 8388609 [3,47] (.B 9225343 (.B 15377563 (.W 16777217 [3,7,113] .L) (.W 16777217 [3,7,113] .L)) (.B 15377563 (.W 16777217 [3,7,113] .L) (.W 16777217 [3,7,113] .L))))) (.W 4194305 [3,5,11,13,229] (.W 8388609 [3,5,47,73,131,359] (.B 9225343 (.B 12581357 (.W 16777217 [3,113] .L) (.B 15377567 (.W 16777217 [3,7,113] .L) (.W 16777217 [3,7,11,23,113] .L))) (.B 12581357 (.W 16777217 [3,113] .L) (.B 15377567 (.W 16777217 [3,7,113] .L) (.W 16777217 [3,5,7,11,23,113] .L)))))))) (.W 2097153 [3,5,7,71,263] (.B 3844391 (.W 4194305 [3,5] (.W 8388609 [3,5,47] .L)) (.W 4194305 [3,5,11,13,229] (.B 6290681 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,47,73,131,359] .L)))))))) (.W 1048577 [3,7,17] (.B 1281463 (.W 2097153 [3,5,7,23,71,263] (.W 4194305 [3,5,7,11,13,61,229] (.W 8388609 [3,5,13,17,47,73,359,829] .L))) (.W 2097153 [3,5,7,23,71,263] (.B 3844391 (.W 4194305 [3,5,7] (.W 8388609 [3,5,47] .L)) (.W 4194305 [3,5,7,11,13,61,229] (.W 8388609 [3,5,13,47,73,131,359,829] .L)))))))) (by decide +kernel)
private theorem p311 : G l242 l244 262145 := B 524287 (by decide) p309 p310
private theorem p312 : G l242 l244 131073 := W [3,5] (by decide +kernel) p311
private theorem p313 : G l242 l241 131073 := B 262111 (by decide) p308 p312
private theorem p314 : G l252 l247 2097153 := L .U (by decide +kernel)
private theorem p315 : G l255 l253 4194305 := L .U (by decide +kernel)
private theorem p316 : G l258 l256 33554433 := L (.B 55352057 .U (.W 67108865 [3,5,29,53,7669] (.W 134217729 [3,5,7,13,19] (.W 268435457 [3,5,11,17,883,1223,3089] (.W 536870913 [3,5,11,29,47,233,967,41669] (.B 885632927 (.W 1073741825 [3,43] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,53] (.W 4294967297 [3,5,11,37,9241] .L)) (.W 2147483649 [3,53] (.W 4294967297 [3,5,11,37] .L))) (.B 2147483647 (.W 2147483649 [3,53] (.W 4294967297 [3,11,37,9241] .L)) (.W 2147483649 [3,53] .L)))) (.W 1073741825 [3,5,43,47,51349] (.B 1180843903 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,53,163] (.B 3905925791 (.W 4294967297 [3,5,37,9241] .L) (.W 4294967297 [3,5,19,37,431,9241] .L))) (.W 2147483649 [3,5,53,163] (.B 3905925791 .L (.W 4294967297 [3,5,19,37,431] .L)))) (.B 2147483647 (.W 2147483649 [3,5,53,163,349] (.B 3905925791 (.W 4294967297 [3,5,37,9241] .L) (.W 4294967297 [3,5,19,37,431,9241] .L))) (.W 2147483649 [3,5,53,163,349] (.B 3905925791 .L (.W 4294967297 [3,5,19,37,431] .L))))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,53,163] (.B 3905925791 (.W 4294967297 [3,5,37,9241] .L) (.W 4294967297 [3,5,19,37,107,431,9241] .L))) (.W 2147483649 [3,5,53,163] .L)) (.B 2147483647 (.W 2147483649 [3,5,53,163,349] (.B 3905925791 (.W 4294967297 [3,37,9241] .L) (.W 4294967297 [3,5,19,37,107,431,9241] .L))) (.W 2147483649 [3,5,53,163,349] .L))))))))))) (by decide +kernel)
private theorem p317 : G l257 l259 33554433 := L (.B 55352057 (.W 67108865 [3,29] (.W 134217729 [3,7,13] (.B 162746911 (.W 268435457 [3,17,83] (.W 536870913 [3,5,233,281] (.B 885632911 (.W 1073741825 [3,43] (.B 1301975287 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,13] (.W 4294967297 [3,5,7,37,9241] .L)) (.W 2147483649 [3,13] (.W 4294967297 [3,5,7,37] .L))) (.B 2147483647 (.W 2147483649 [3,13] (.W 4294967297 [3,7,37,9241] .L)) (.W 2147483649 [3,13] .L))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,13] (.W 4294967297 [3,5,37,9241] .L)) (.W 2147483649 [3,13] .L)) (.B 2147483647 (.W 2147483649 [3,13] (.W 4294967297 [3,37,9241] .L)) (.W 2147483649 [3,13] .L))))) (.W 1073741825 [3,43] (.B 1301975287 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,5,7,37,311,9241] .L)) (.W 2147483649 [3] .L)) (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,7,37,311,9241] .L)) (.W 2147483649 [3] .L))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] .L) (.W 2147483649 [3] .L)) (.B 2147483647 (.W 2147483649 [3] .L) (.W 2147483649 [3] .L)))))))) (.W 268435457 [3,17,83] (.W 536870913 [3,5,233] (.B 885632911 (.W 1073741825 [3,17,43] .L) (.W 1073741825 [3,17,43] .L))))))) (.B 61030091 (.W 67108865 [3,29] (.W 134217729 [3,7,13] (.W 268435457 [3,17,641] (.W 536870913 [3,5,233] (.W 1073741825 [3,5,43] .L))))) (.W 67108865 [3,5,29,53,7669] (.W 134217729 [3,5,7,13,19] (.B 162746911 (.W 268435457 [3,5,11,17,1223,3089] (.W 536870913 [3,5,11,47,233,281,967,41669] (.B 885632927 .L (.W 1073741825 [3,5,43,47,51349] .L)))) (.W 268435457 [3,5,11,17,23,1223,3089] (.W 536870913 [3,5,11,47,233,967,41669] .L))))))) (by decide +kernel)
private theorem p318 : G l257 l256 33554433 := B 40686727 (by decide) p316 p317
private theorem p319 : G l257 l256 16777217 := W [3,5,13,19,31] (by decide +kernel) p318
private theorem p320 : G l257 l256 8388609 := W [3,5,7,11,13,1447] (by decide +kernel) p319
private theorem p321 : G l254 l260 8388609 := L (.W 16777217 [3,5,7,11,13,1447] (.B 27676031 (.W 33554433 [3,5,31] (.B 40686727 (.W 67108865 [3,29] (.W 134217729 [3,7,13,71] (.W 268435457 [3,17] .L))) (.W 67108865 [3,29] (.W 134217729 [3,7,13,71] .L)))) (.W 33554433 [3,5,13,19,31] (.B 40686727 (.W 67108865 [3,5,13,29,53,7669] (.W 134217729 [3,5,7,13,19] .L)) (.B 61030091 (.W 67108865 [3,5,29] (.W 134217729 [3,7,13] .L)) (.W 67108865 [3,5,13,29,53,7669] (.W 134217729 [3,5,7,13,19] .L))))))) (by decide +kernel)
private theorem p322 : G l254 l256 8388609 := B 9225343 (by decide) p320 p321
private theorem p323 : G l254 l256 4194305 := W [3,5,7,29,47,359] (by decide +kernel) p322
private theorem p324 : G l254 l253 4194305 := B 6291437 (by decide) p315 p323
private theorem p325 : G l251 l261 4194305 := L (.B 6291437 (.W 8388609 [3,47] (.B 9225343 (.W 16777217 [3,5,113,1447] (.W 33554433 [3,5,11,19,31] (.B 41007103 (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,11,19] (.W 268435457 [3,7,17] (.B 402651967 (.W 536870913 [3,5,233,307] .L) (.W 536870913 [3,5,233,307] .L))))) (.W 67108865 [3,5,29] (.W 134217729 [3,7,11,19,23] (.W 268435457 [3,5,7,17] .L)))))) (.W 16777217 [3,5,113,1447] (.W 33554433 [3,11,19,31] (.B 41007103 (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,11,19] .L)) (.W 67108865 [3,5,29] (.W 134217729 [3,7,11,19,23] .L))))))) (.W 8388609 [3,5,7,23,29,47,73,359] (.B 9225343 (.W 16777217 [3,5,7,11,23,113,1447] (.B 30755327 (.W 33554433 [3,5,31] (.W 67108865 [3,5,29] (.B 123021307 (.W 134217729 [3,7,13,19] .L) (.W 134217729 [3,7,13,19] .L)))) (.W 33554433 [3,5,7,11,13,19,31] (.B 41007103 (.B 49938431 (.W 67108865 [3,29] (.W 134217729 [3,5,7,13] .L)) (.B 55352057 (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,13,19] .L)) (.W 67108865 [3,5,29,53,7669] (.W 134217729 [3,5,7,13,19] .L)))) (.B 49938431 (.W 67108865 [3,29] (.W 134217729 [3,7,13] .L)) (.B 55352057 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29,31,53,7669] (.W 134217729 [3,5,7,13,19,23,61] .L)))))))) (.W 16777217 [3,5,7,11,23,113,1447] (.B 27676031 (.W 33554433 [3,5,11,31] (.B 41007103 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29] .L))) (.B 30755327 (.W 33554433 [3,5,11,31] (.W 67108865 [3,5,29] .L)) (.W 33554433 [3,5,7,11,13,19,31] (.B 41007103 (.B 49938431 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,13,29,53,7669] .L)) (.B 49938431 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,13,29,31,53,7669] .L)))))))))) (by decide +kernel)
private theorem p326 : G l251 l253 4194305 := B 5085841 (by decide) p324 p325
private theorem p327 : G l251 l253 2097153 := W [3,5,11,13,41,229] (by decide +kernel) p326
private theorem p328 : G l251 l247 2097153 := B 2562943 (by decide) p314 p327
private theorem p329 : G l251 l247 1048577 := W [3,5,7,71,263] (by decide +kernel) p328
private theorem p330 : G l251 l247 524289 := W [3,5,7,17] (by decide +kernel) p329
private theorem p331 : G l250 l262 524289 := L (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,71,263] (.B 2562943 (.B 3145721 (.W 4194305 [3,5,41] (.W 8388609 [3,5,47] (.B 9225343 (.W 16777217 [3,19,113,1447] (.W 33554433 [3,5,31,2357] .L)) (.W 16777217 [3,19,113,1447] (.W 33554433 [3,11,31,2357] .L))))) (.W 4194305 [3,5,11,13,41,229] (.W 8388609 [3,5,23,29,47,73,359] (.B 9225343 (.B 15377657 (.B 16777183 (.W 16777217 [3,113,1447] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,113,1447] (.W 33554433 [3,5,31] .L))) (.B 16777183 (.W 16777217 [3,7,11,23,113,1447] (.W 33554433 [3,5,19,31,2357] .L)) (.W 16777217 [3,7,11,23,47,113,1447] (.W 33554433 [3,5,19,31,2357] .L)))) (.B 15377657 (.B 16777183 (.W 16777217 [3,113,1447] (.W 33554433 [3,5,11,31] .L)) (.W 16777217 [3,113,1447] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,23,113,1447] (.B 27676031 (.W 33554433 [3,5,31,2357] .L) (.W 33554433 [3,5,11,19,31,2357] .L))) (.W 16777217 [3,5,7,11,23,47,113,1447] (.B 27676031 .L (.W 33554433 [3,5,11,19,31,2357] .L))))))))) (.B 3145721 (.W 4194305 [3,5,41] (.B 5085841 (.W 8388609 [3,47] (.B 9225343 (.W 16777217 [3,13,19,1447] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,13,19,1447] .L))) (.W 8388609 [3,47] (.B 9225343 (.W 16777217 [3,5,19,113,1447] .L) (.W 16777217 [3,5,19,113,1447] .L))))) (.W 4194305 [3,5,11,13,41,229] (.B 5085841 (.W 8388609 [3,5,23,29,47,359] (.B 9225343 (.B 16777183 (.W 16777217 [3,7,11,13,1447] .L) (.W 16777217 [3,7,11,13,47,1447] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,13,1447] .L) (.W 16777217 [3,5,7,11,13,47,1447] .L)))) (.W 8388609 [3,5,23,29,47,73,359] (.B 9225343 (.B 16777183 (.W 16777217 [3,5,7,11,23,113,1447] .L) (.W 16777217 [3,5,7,11,23,47,113,1447] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,23,113,1447] .L) (.W 16777217 [3,5,7,11,23,47,113,1447] .L)))))))))) (by decide +kernel)
private theorem p332 : G l250 l247 524289 := B 1048573 (by decide) p330 p331
private theorem p333 : G l250 l247 262145 := W [3] (by decide +kernel) p332
private theorem p334 : G l249 l263 262145 := L (.W 524289 [3] (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,71,263] (.B 2562943 (.W 4194305 [3,5,11,13,41,229] (.W 8388609 [3,5,29,47,73,359] .L)) (.W 4194305 [3,5,11,13,41,229] (.B 5085841 .L (.W 8388609 [3,5,23,29,47,73,359] .L))))))) (by decide +kernel)
private theorem p335 : G l249 l247 262145 := B 524287 (by decide) p333 p334
private theorem p336 : G l248 l264 262145 := L (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,13,71,263] (.B 2562943 (.W 4194305 [3,5,7,11,13,229] (.B 6291437 (.W 8388609 [3,5,47,137] .L) (.W 8388609 [3,5,7,17,47,73,137,359] (.B 9225343 (.B 15377657 .L (.W 16777217 [3,5,11,23,113] .L)) (.B 15377657 .L (.W 16777217 [3,5,11,23,113] .L)))))) (.W 4194305 [3,5,7,11,13,229] (.B 5085841 (.B 6291437 (.W 8388609 [3,47,137] .L) (.W 8388609 [3,5,7,17,47,137,359] .L)) (.B 6291437 (.W 8388609 [3,47,137] .L) (.W 8388609 [3,5,7,17,23,47,73,137,359] .L))))))) (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,13,71,263] (.B 2562943 (.B 3145721 (.W 4194305 [3,5] (.W 8388609 [3,5,47,137] .L)) (.W 4194305 [3,5,7,11,13,229] (.W 8388609 [3,5,17,23,47,73,137,359] .L))) (.B 3145721 (.W 4194305 [3,5] (.B 5085841 (.W 8388609 [3,47,137] .L) (.W 8388609 [3,47,137] .L))) (.W 4194305 [3,5,7,11,13,229] (.B 5085841 (.W 8388609 [3,5,17,23,47,137,359] .L) (.W 8388609 [3,5,17,23,47,73,137,359] .L))))))))) (.W 524289 [3] (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,13,71,263] (.B 2562943 (.W 4194305 [3,5,7,11,13,229] .L) (.W 4194305 [3,5,7,11,13,229] .L)))))) (by decide +kernel)
private theorem p337 : G l248 l247 262145 := B 524221 (by decide) p335 p336
private theorem p338 : G l248 l247 131073 := W [3,5] (by decide +kernel) p337
private theorem p339 : G l193 l265 131073 := L (.W 262145 [3,5] (.B 524287 (.W 524289 [3] (.B 1048447 (.B 1048573 (.W 1048577 [3,5,7,17] (.B 2096893 (.W 2097153 [3,5,7,71,263] (.B 2562943 (.W 4194305 [3,5,11,13,229] .L) (.W 4194305 [3,5,11,13,229] .L))) (.W 2097153 [3,5,7,71,263] (.B 2562943 (.W 4194305 [3,5,11,13,229] .L) (.W 4194305 [3,5,11,13,229] .L))))) (.W 1048577 [3,5,7,17] (.B 2096893 (.W 2097153 [3,5,7,71,263] (.B 2562943 (.B 3145721 (.W 4194305 [3,5] .L) (.W 4194305 [3,5,11,13,229] .L)) (.B 3145721 (.W 4194305 [3,5] .L) (.W 4194305 [3,5,11,13,229] .L)))) (.W 2097153 [3,5,7,71,263] (.B 2562943 (.B 3145721 (.W 4194305 [3,5] .L) (.W 4194305 [3,5,11,13,229] .L)) (.B 3145721 (.W 4194305 [3,5] .L) (.W 4194305 [3,5,11,13,229] .L))))))) (.B 1048573 (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,23,71,263] (.B 2562943 (.W 4194305 [3,5,7,11,13,61,229] .L) (.W 4194305 [3,5,7,11,13,61,229] .L)))) (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,23,71,263] (.B 2562943 (.B 3145721 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7,11,13,61,229] .L)) (.B 3145721 .L (.W 4194305 [3,5,7,11,13,61,229] .L)))))))) (.W 524289 [3] (.B 1048447 (.W 1048577 [3,5,7,17] (.B 2096893 (.W 2097153 [3,5,7,71,263] .L) (.W 2097153 [3,5,7,71,263] .L))) (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,23,71,263] .L)))))) (by decide +kernel)
private theorem p340 : G l193 l247 131073 := B 262111 (by decide) p338 p339
private theorem p341 : G l193 l241 131073 := B 160183 (by decide) p313 p340
private theorem p342 : G l193 l241 65537 := W [3] (by decide +kernel) p341
private theorem p343 : G l193 l190 65537 := B 131071 (by decide) p307 p342
private theorem p344 : G l273 l266 1048577 := L .U (by decide +kernel)
private theorem p345 : G l275 l274 1048577 := L .U (by decide +kernel)
private theorem p346 : G l277 l276 2097153 := L (.B 4194271 .U (.W 4194305 [3,5,41] (.W 8388609 [3,5,7,47] (.B 15377563 (.W 16777217 [3,11,71,113,1447] (.B 33292033 .U (.W 33554433 [3,5,7,31] (.B 67108351 .U (.W 67108865 [3,5,7,29] (.W 134217729 [3,5,7,13,19,257] (.B 146454367 (.W 268435457 [3,11,17] (.W 536870913 [3,5,13,233] (.W 1073741825 [3,43,8941] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,13] (.W 4294967297 [3,5,13,37,9241] .L)) (.W 2147483649 [3,5,13] .L)) (.B 2147483647 (.W 2147483649 [3,5,13] (.W 4294967297 [3,13,37,9241] .L)) (.W 2147483649 [3,5,13] .L)))))) (.W 268435457 [3,7,11,17,131] (.W 536870913 [3,5,13,19,233] (.W 1073741825 [3,5,7,41,43,8941] (.B 2130434143 .L (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,13] .L) (.W 2147483649 [3,5,13] .L)) (.B 2147483647 (.W 2147483649 [3,5,13] .L) (.W 2147483649 [3,5,13] .L)))))))))))))) (.W 16777217 [3,11,71,113,1447] (.B 33292033 (.W 33554433 [3,5,7,31] (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,13] (.B 246041023 (.W 268435457 [3,17] (.W 536870913 [3,5,19,233] .L)) (.W 268435457 [3,17] (.W 536870913 [3,5,19,233] .L)))))) (.W 33554433 [3,5,7,31] (.B 67108351 (.W 67108865 [3,5,7,29] (.W 134217729 [3,5,7,13,19,31] (.B 146454367 (.B 246041023 (.W 268435457 [3,17] .L) (.W 268435457 [3,17] .L)) (.B 246041023 (.W 268435457 [3,7,17,131] .L) (.W 268435457 [3,7,17,131] .L))))) (.W 67108865 [3,5,7,29] (.W 134217729 [3,5,7,13,19] (.B 146454367 (.B 246041023 (.W 268435457 [3,11,17] .L) (.W 268435457 [3,11,17] .L)) (.B 246041023 (.W 268435457 [3,7,11,17,131] .L) (.W 268435457 [3,7,11,17,131] .L))))))))))))) (by decide +kernel)
private theorem p347 : G l280 l278 4194305 := L .U (by decide +kernel)
private theorem p348 : G l282 l281 8388609 := L (.W 16777217 [3,113,1447] (.B 33554167 .U (.W 33554433 [3,5,31,79] (.W 67108865 [3,5,11,29,373] (.W 134217729 [3,5,7,13,19,229] (.W 268435457 [3,7,11,17,43,131] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,43,389] .L)))))))) (by decide +kernel)
private theorem p349 : G l284 l283 8388609 := L (.W 16777217 [3,11,113,1447] (.B 33554167 (.W 33554433 [3,5,7,31] (.W 67108865 [3,5,7,17,29] (.W 134217729 [3,5,7,13,19] (.B 146454367 .U (.W 268435457 [3,5,7,17,131,281] (.W 536870913 [3,5,19,233] (.B 1073733343 (.W 1073741825 [3,5,7,41,43] (.B 2130434143 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,9241] (.W 8589934593 [3,7,17,173] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7] .L))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7] .L)))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.B 4261412863 (.W 4294967297 [3,5,7,37,9241] (.W 8589934593 [3,5,7,17,173] .L)) (.W 4294967297 [3,5,7,37,9241] (.W 8589934593 [3,5,7,17,173] .L)))) (.W 2147483649 [3,5] (.B 4261412863 (.W 4294967297 [3,5,7,37] .L) (.W 4294967297 [3,5,7,37] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.B 4261412863 (.W 4294967297 [3,7,37,9241] .L) (.W 4294967297 [3,7,11,37,9241] .L))) (.W 2147483649 [3,5] (.B 4261412863 (.W 4294967297 [3,7,37] .L) (.W 4294967297 [3,7,11,37] .L))))))) (.W 1073741825 [3,5,7,41,43] (.B 2130434143 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7] .L))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7] .L)))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.B 4261412863 (.W 4294967297 [3,5,7,37,9241] .L) (.W 4294967297 [3,5,7,37,9241] .L))) (.W 2147483649 [3,5] (.B 4261412863 (.W 4294967297 [3,5,7,37] .L) (.W 4294967297 [3,5,7,37] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.B 4261412863 (.W 4294967297 [3,5,7,37,9241] .L) (.W 4294967297 [3,5,7,11,37,9241] .L))) (.W 2147483649 [3,5] (.B 4261412863 (.W 4294967297 [3,5,7,37] .L) (.W 4294967297 [3,5,7,11,37] .L)))))))))))))) (.W 33554433 [3,5,7,31] (.W 67108865 [3,5,7,29] (.W 134217729 [3,5,7,13,19,229] (.B 146454367 (.W 268435457 [3,17,281] (.W 536870913 [3,5,7,13,233] .L)) (.W 268435457 [3,7,17,131,281] (.W 536870913 [3,5,7,19,233] .L)))))))) (by decide +kernel)
private theorem p350 : G l279 l285 8388609 := L (.W 16777217 [3,5,7,11,23,113,1447] (.B 33554167 (.W 33554433 [3,5,7,13,19,31,59,79] (.B 49938431 (.W 67108865 [3,17,29] (.W 134217729 [3,5,7,13] (.W 268435457 [3,5,13,17] (.W 536870913 [3,5,7,19,233] .L)))) (.B 55352831 (.W 67108865 [3,5,11,17,29] (.W 134217729 [3,5,7,13,19] (.W 268435457 [3,5,7,17,43,131] (.W 536870913 [3,5,7,233] .L)))) (.B 61510271 (.W 67108865 [3,5,7,17,29] (.W 134217729 [3,5,7,13,19] (.B 146454367 (.W 268435457 [3,5,17,37] (.W 536870913 [3,5,13,233] .L)) (.W 268435457 [3,5,7,17,37,131] (.W 536870913 [3,5,19,233] .L))))) (.W 67108865 [3,5,7,11,17,29,53,7669] (.B 123020543 (.W 134217729 [3,5,7,13,19] (.B 146454367 (.W 268435457 [3,5,17] .L) (.W 268435457 [3,5,7,17,131] .L))) (.W 134217729 [3,5,7,13,19,1487] (.B 146454367 (.B 201325001 (.W 268435457 [3,17] .L) (.B 246041087 (.W 268435457 [3,5,17] .L) (.W 268435457 [3,5,17,1223,3089] .L))) (.B 201325001 (.W 268435457 [3,7,17,43,131] .L) (.B 219681551 (.W 268435457 [3,5,17] .L) (.B 246041087 (.W 268435457 [3,5,7,17,131] .L) (.W 268435457 [3,5,7,17,43,97,109,131,577,1223,3089] .L)))))))))))) (.W 33554433 [3,5,7,13,19,31,59,79] (.B 49938431 (.W 67108865 [3,29] (.W 134217729 [3,5,7,13,229] (.W 268435457 [3,13,17] .L))) (.B 55352831 (.W 67108865 [3,5,11,29] (.W 134217729 [3,5,7,13,19,229] (.W 268435457 [3,7,17,43,131] .L))) (.B 61510271 (.W 67108865 [3,5,7,29] (.W 134217729 [3,5,7,13,19,229] (.B 146454367 (.W 268435457 [3,17,37] .L) (.W 268435457 [3,7,17,37,131] .L)))) (.W 67108865 [3,5,7,11,17,29,53,2707,7669] (.B 123020543 (.W 134217729 [3,5,7,13,19,229] (.B 146454367 (.W 268435457 [3,17] .L) (.W 268435457 [3,7,17,131] .L))) (.W 134217729 [3,5,7,13,19,41,229,1487] (.B 146454367 (.B 246041087 (.W 268435457 [3,17] .L) (.W 268435457 [3,5,13,17,1223,3089] .L)) (.B 219681551 (.W 268435457 [3,17] .L) (.B 246041087 (.W 268435457 [3,7,17,131] .L) (.W 268435457 [3,5,7,13,17,43,97,109,131,577,1223,3089] .L))))))))))))) (by decide +kernel)
private theorem p351 : G l279 l283 8388609 := B 15377567 (by decide) p349 p350
private theorem p352 : G l279 l281 8388609 := B 13838207 (by decide) p348 p351
private theorem p353 : G l279 l281 4194305 := W [3,5,7,29,47,73,113,131] (by decide +kernel) p352
private theorem p354 : G l279 l278 4194305 := B 6291437 (by decide) p347 p353
private theorem p355 : G l279 l278 2097153 := W [3,5,11,13,17,41] (by decide +kernel) p354
private theorem p356 : G l272 l286 2097153 := L (.W 4194305 [3,5,11,13,17,41] (.B 6291437 (.W 8388609 [3,5,47] (.W 16777217 [3,11,71,113,1447] (.B 33292033 (.W 33554433 [3,7,19,31,79] (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,11] .L))) (.W 33554433 [3,7,19,31,79] (.B 67108351 (.W 67108865 [3,5,7,11,29] (.W 134217729 [3,5,7,11,19,31] .L)) (.W 67108865 [3,5,7,11,29] (.W 134217729 [3,5,7,11,19] .L))))))) (.W 8388609 [3,5,7,29,47,73,113,131,1873] (.B 13838207 (.W 16777217 [3,71,113,1447] (.B 33292033 (.W 33554433 [3,5,31,79] (.W 67108865 [3,5,29,373] .L)) (.W 33554433 [3,5,31,79] (.B 67108351 (.W 67108865 [3,5,11,29,373] .L) (.W 67108865 [3,5,11,29,373] .L))))) (.B 15377567 (.W 16777217 [3,11,71,113,1447] (.B 33292033 (.W 33554433 [3,5,7,31] (.W 67108865 [3,5,7,29] .L)) (.W 33554433 [3,5,7,31] (.B 67108351 (.W 67108865 [3,5,7,29] .L) (.W 67108865 [3,5,7,29] .L))))) (.W 16777217 [3,5,7,11,23,71,113,1447] (.B 33292033 (.W 33554433 [3,5,7,13,19,31,79] (.B 55352831 (.W 67108865 [3,5,29] .L) (.B 61510271 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29,53,7669] .L)))) (.W 33554433 [3,5,7,13,19,31,59,79,233] (.B 49938431 (.B 67108351 (.W 67108865 [3,29] .L) (.W 67108865 [3,29] .L)) (.B 55352831 (.B 67108351 (.W 67108865 [3,5,11,29] .L) (.W 67108865 [3,5,11,29] .L)) (.B 61510271 (.B 67108351 (.W 67108865 [3,5,7,29] .L) (.W 67108865 [3,5,7,29] .L)) (.B 67108351 (.W 67108865 [3,5,7,11,17,29,53,7669] .L) (.W 67108865 [3,5,7,11,17,29,53,97,7669] .L))))))))))))) (by decide +kernel)
private theorem p357 : G l272 l278 2097153 := B 4194271 (by decide) p355 p356
private theorem p358 : G l272 l276 2097153 := B 3844391 (by decide) p346 p357
private theorem p359 : G l272 l276 1048577 := W [3,5,7,71] (by decide +kernel) p358
private theorem p360 : G l272 l274 1048577 := B 1281463 (by decide) p345 p359
private theorem p361 : G l272 l266 1048577 := B 1153183 (by decide) p344 p360
private theorem p362 : G l272 l266 524289 := W [3,13,17] (by decide +kernel) p361
private theorem p363 : G l289 l287 1048577 := L .U (by decide +kernel)
private theorem p364 : G l291 l290 2097153 := L (.B 4194271 .U (.W 4194305 [3,5,41] (.W 8388609 [3,5,47] (.W 16777217 [3,13,19,71,113,1447] (.B 33292033 (.W 33554433 [3,31,79] (.W 67108865 [3,5,29] (.W 134217729 [3,5,7] (.B 201326143 (.W 268435457 [3,17,283] .L) (.W 268435457 [3,17,283] .L))))) (.W 33554433 [3,31,79] (.B 67108351 (.W 67108865 [3,5,11,29] (.W 134217729 [3,5,7,19,31] (.B 201326143 (.W 268435457 [3,7,17,43,283] .L) (.W 268435457 [3,7,17,43,283] .L)))) (.W 67108865 [3,5,11,29] (.W 134217729 [3,5,7,19] (.B 201326143 (.W 268435457 [3,7,11,17,43,283] .L) (.W 268435457 [3,7,11,17,43,283] .L))))))))))) (by decide +kernel)
private theorem p365 : G l293 l292 2097153 := L (.B 4194271 .U (.W 4194305 [3,5,41] (.W 8388609 [3,47] (.B 15377563 (.B 16777183 (.W 16777217 [3,13,71,113,1447] (.B 33292033 (.W 33554433 [3,5,31] (.W 67108865 [3,5,29] (.W 134217729 [3,7,19,257] (.W 268435457 [3,17,283] (.W 536870913 [3,5,233] (.W 1073741825 [3,5,43] (.B 2147483647 (.W 2147483649 [3,13,17] .L) (.W 2147483649 [3,13,17] .L)))))))) (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,29] (.W 134217729 [3,7,19,31,257] (.W 268435457 [3,7,17,283] (.B 536866807 (.W 536870913 [3,5,167,233] (.W 1073741825 [3,5,29,43] .L)) (.W 536870913 [3,5,167,233] (.W 1073741825 [3,5,43] .L)))))) (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,19,257] (.W 268435457 [3,7,11,17,283] (.W 536870913 [3,5,13,167,233] .L)))))))) (.W 16777217 [3,13,71,113,1447] (.B 33292033 (.W 33554433 [3,5,31] (.W 67108865 [3,5,29] (.W 134217729 [3,7,257] (.W 268435457 [3,7,17,283] .L)))) (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,29] (.W 134217729 [3,7,19,31,109,257] (.W 268435457 [3,7,17,283] .L))) (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,19,109,257] (.W 268435457 [3,7,11,17,283] .L)))))))) (.B 16777183 (.W 16777217 [3,13,71,113,1447] (.B 33292033 (.W 33554433 [3,5,31] (.W 67108865 [3,5,29] (.W 134217729 [3,7,19] (.B 246041023 (.W 268435457 [3,17,283] .L) (.W 268435457 [3,17,283] .L))))) (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,29] (.W 134217729 [3,7,19,31] (.B 246041023 (.W 268435457 [3,7,17,283] .L) (.W 268435457 [3,7,17,283] .L)))) (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,19] (.B 246041023 (.W 268435457 [3,7,11,17,283] .L) (.W 268435457 [3,7,11,17,283] .L)))))))) (.W 16777217 [3,13,71,113,1447] (.B 33292033 (.W 33554433 [3,31] (.W 67108865 [3,5,29] (.W 134217729 [3,7] .L))) (.W 33554433 [3,31] (.B 67108351 (.W 67108865 [3,5,29] (.W 134217729 [3,7,19,31,109] .L)) (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,19,109] .L))))))))))) (by decide +kernel)
private theorem p366 : G l295 l294 2097153 := L (.W 4194305 [3,5,11,13,41] (.W 8388609 [3,5,7,19,23,29,47,73,131] (.B 15377567 (.B 16777183 (.W 16777217 [3,13,113,1447] (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,5,7,17,29] (.W 134217729 [3,7,19] (.W 268435457 [3,5,7,17,281,283] (.W 536870913 [3,5,167,233] .L))))) (.W 33554433 [3,5,31] (.W 67108865 [3,5,7,29] (.W 134217729 [3,7,19,229] (.W 268435457 [3,7,17,281,283] .L)))))) (.W 16777217 [3,13,113,1447] (.B 33554167 (.W 33554433 [3,31] (.W 67108865 [3,5,7,17,29] (.W 134217729 [3,7,19,109] (.W 268435457 [3,5,7,17,281,283] .L)))) (.W 33554433 [3,31] (.W 67108865 [3,5,7,29] (.W 134217729 [3,7,19,109,229] .L)))))) (.B 16777183 (.W 16777217 [3,5,7,11,13,23,113,1447] (.B 33554167 (.W 33554433 [3,5,17,19,31,79] (.B 49938431 (.W 67108865 [3,5,17,29] (.W 134217729 [3,5,7,19] (.W 268435457 [3,5,13,17,283] .L))) (.B 61510271 (.W 67108865 [3,5,17,29] (.W 134217729 [3,7,19] (.W 268435457 [3,5,7,17,37,283] .L))) (.W 67108865 [3,5,11,17,29,83,7669] (.B 100663097 (.W 134217729 [3,5,7,19] (.W 268435457 [3,5,7,17,43,283] .L)) (.B 123020543 (.W 134217729 [3,7,19] (.W 268435457 [3,5,7,17,283] .L)) (.W 134217729 [3,5,7,19] (.B 201325001 (.W 268435457 [3,7,17,43,283] .L) (.B 246041087 (.W 268435457 [3,5,7,17,283] .L) (.W 268435457 [3,5,7,17,43,109,283,577,1223,3089] .L)))))))))) (.W 33554433 [3,5,17,19,31,79] (.B 49938431 (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,19,229] (.W 268435457 [3,13,17,283] .L))) (.B 61510271 (.W 67108865 [3,5,29] (.W 134217729 [3,7,19,229] (.W 268435457 [3,7,17,37,283] .L))) (.W 67108865 [3,5,11,29,83,2707,7669] (.B 100663097 (.W 134217729 [3,5,7,19,229] (.W 268435457 [3,7,17,43,283] .L)) (.B 123020543 (.W 134217729 [3,7,19,229] .L) (.W 134217729 [3,5,7,19,41,229] (.B 246041087 .L (.W 268435457 [3,5,7,13,17,43,109,283,577,1223,3089] .L))))))))))) (.W 16777217 [3,5,7,11,13,23,47,113,1447] (.B 33554167 (.W 33554433 [3,5,17,19,31,79] (.B 49938431 (.W 67108865 [3,5,17,29] (.W 134217729 [3,5,7] .L)) (.B 61510271 (.W 67108865 [3,5,17,29] (.W 134217729 [3,7,19,109] .L)) (.W 67108865 [3,5,11,17,19,29,83,7669] (.B 123020543 (.W 134217729 [3,7,19,109] .L) (.W 134217729 [3,5,7,17,19,109] .L)))))) (.W 33554433 [3,5,17,19,31,79] (.B 49938431 (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,229] .L)) (.B 61510271 (.W 67108865 [3,5,29] (.W 134217729 [3,7,19,109,229] .L)) (.W 67108865 [3,5,11,19,29,83,2707,7669] (.B 123020543 (.W 134217729 [3,7,19,109,229] .L) (.W 134217729 [3,5,7,17,19,41,109,229] .L)))))))))))) (by decide +kernel)
private theorem p367 : G l288 l296 2097153 := L (.W 4194305 [3,5,11,13,41] (.W 8388609 [3,5,19,23,29,47,73,131,1873] (.B 15377567 (.B 16777183 (.W 16777217 [3,13,71,113,1447] (.B 33292033 (.W 33554433 [3,5,31] (.W 67108865 [3,5,7,29] .L)) (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,7,29] .L) (.W 67108865 [3,5,7,29] .L))))) (.W 16777217 [3,13,71,113,1447] (.B 33292033 (.W 33554433 [3,31] (.W 67108865 [3,5,7,29] .L)) (.W 33554433 [3,31] (.B 67108351 (.W 67108865 [3,5,7,29] .L) (.W 67108865 [3,5,7,29] .L)))))) (.B 16777183 (.W 16777217 [3,5,7,11,13,23,71,113,1447] (.B 33292033 (.W 33554433 [3,5,17,19,31,79] (.B 61510271 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29,83,7669] .L))) (.W 33554433 [3,5,17,19,31,79,233] (.B 49938431 (.B 67108351 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29] .L)) (.B 61510271 (.B 67108351 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29] .L)) (.B 67108351 (.W 67108865 [3,5,11,29,83,7669] .L) (.W 67108865 [3,5,11,29,83,97,7669] .L))))))) (.W 16777217 [3,5,7,11,13,23,47,71,113,1447] (.B 33292033 (.W 33554433 [3,5,17,19,31,79] (.B 61510271 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,19,29,83,7669] .L))) (.W 33554433 [3,5,17,19,31,79,233] (.B 49938431 (.B 67108351 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29] .L)) (.B 61510271 (.B 67108351 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29] .L)) (.B 67108351 (.W 67108865 [3,5,11,19,29,83,7669] .L) (.W 67108865 [3,5,11,19,29,83,97,7669] .L))))))))))) (by decide +kernel)
private theorem p368 : G l288 l294 2097153 := B 4194271 (by decide) p366 p367
private theorem p369 : G l288 l292 2097153 := B 3844391 (by decide) p365 p368
private theorem p370 : G l288 l290 2097153 := B 3145721 (by decide) p364 p369
private theorem p371 : G l288 l290 1048577 := W [3,5,7,71] (by decide +kernel) p370
private theorem p372 : G l288 l287 1048577 := B 1281463 (by decide) p363 p371
private theorem p373 : G l299 l297 2097153 := L (.B 4194271 .U (.W 4194305 [3,5,41] (.W 8388609 [3,5,47] (.W 16777217 [3,7,11,19,71,113,1447] (.B 33292033 (.W 33554433 [3,7,31] (.W 67108865 [3,5,29] (.W 134217729 [3,5,7] .L))) (.W 33554433 [3,7,31] (.B 67108351 (.W 67108865 [3,5,7,29] (.W 134217729 [3,5,7,19,31] .L)) (.W 67108865 [3,5,7,29] (.W 134217729 [3,5,7,19] .L))))))))) (by decide +kernel)
private theorem p374 : G l301 l300 2097153 := L (.W 4194305 [3,5,11,13,17,41] (.W 8388609 [3,5,7,17,23,29,47,73,113] (.B 13838207 (.B 16777183 (.W 16777217 [3,7,113,1447] (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,5,17,29,373] (.W 134217729 [3,7,19] (.B 164027263 (.W 268435457 [3,5,7,11,17] .L) (.W 268435457 [3,5,7,11,17] .L))))) (.W 33554433 [3,5,31] (.W 67108865 [3,5,29,373] (.W 134217729 [3,7,19,229] .L))))) (.W 16777217 [3,7,113,1447] (.B 33554167 (.W 33554433 [3,31] (.W 67108865 [3,5,17,29,373] (.W 134217729 [3,7,19,109] .L))) (.W 33554433 [3,31] (.W 67108865 [3,5,29,373] (.W 134217729 [3,7,19,109,229] .L)))))) (.B 16777183 (.W 16777217 [3,5,7,11,23,113,1447] (.B 33554167 (.W 33554433 [3,5,7,19,31,59,97] (.B 49938431 (.W 67108865 [3,5,17,29] (.W 134217729 [3,5,7,19] .L)) (.B 55352831 (.W 67108865 [3,5,17,29] (.W 134217729 [3,7,19] .L)) (.W 67108865 [3,5,7,17,29,7669,10357] (.B 100663097 (.W 134217729 [3,5,7,19] .L) (.W 134217729 [3,5,7,11,19,1487] .L)))))) (.W 33554433 [3,5,7,19,31,59,97] (.B 49938431 (.W 67108865 [3,5,29] (.W 134217729 [3,5,7,19,229] .L)) (.B 55352831 (.W 67108865 [3,5,29] (.W 134217729 [3,7,19,229] .L)) (.W 67108865 [3,5,7,17,29,2707,7669,10357] (.B 100663097 (.W 134217729 [3,5,7,19,229] .L) (.W 134217729 [3,5,7,11,19,41,229,1487] .L)))))))) (.W 16777217 [3,5,7,11,23,47,113,1447] (.B 33554167 (.W 33554433 [3,5,7,19,31,59,97] (.B 49938431 (.W 67108865 [3,5,17,29] (.W 134217729 [3,5,7] .L)) (.B 55352831 (.W 67108865 [3,5,17,29] (.W 134217729 [3,7,19,109] .L)) (.W 67108865 [3,5,7,17,19,29,7669,10357] (.W 134217729 [3,5,7,11,17,19,109,1487] .L))))) (.W 33554433 [3,5,7,19,31,59,97] (.B 49938431 (.W 67108865 [3,5,29] .L) (.B 55352831 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,7,17,19,29,2707,7669,10357] .L)))))))))) (by decide +kernel)
private theorem p375 : G l298 l302 2097153 := L (.W 4194305 [3,5,11,13,17,41] (.W 8388609 [3,5,17,23,29,47,73,113,1873] (.B 13838207 (.B 16777183 (.W 16777217 [3,7,71,113,1447] (.B 33292033 (.W 33554433 [3,5,31] (.W 67108865 [3,5,29,373] .L)) (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,29,373] .L) (.W 67108865 [3,5,29,373] .L))))) (.W 16777217 [3,7,71,113,1447] (.B 33292033 (.W 33554433 [3,31] (.W 67108865 [3,5,29,373] .L)) (.W 33554433 [3,31] (.B 67108351 (.W 67108865 [3,5,29,373] .L) (.W 67108865 [3,5,29,373] .L)))))) (.B 16777183 (.W 16777217 [3,5,7,11,23,71,113,1447] (.B 33292033 (.W 33554433 [3,5,7,19,31,97] (.B 55352831 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29,7669,10357] .L))) (.W 33554433 [3,5,7,19,31,59,97,233] (.B 49938431 (.B 67108351 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29] .L)) (.B 55352831 (.B 67108351 (.W 67108865 [3,5,29] .L) (.W 67108865 [3,5,29] .L)) (.B 67108351 (.W 67108865 [3,5,7,17,29,7669,10357] .L) (.W 67108865 [3,5,7,17,29,97,7669,10357] .L))))))) (.W 16777217 [3,5,7,11,23,47,71,113,1447] (.B 33292033 (.W 33554433 [3,5,7,19,31,97] .L) (.W 33554433 [3,5,7,19,31,59,97,233] (.B 49938431 .L (.B 55352831 .L (.B 67108351 (.W 67108865 [3,5,7,17,19,29,7669,10357] .L) (.W 67108865 [3,5,7,17,19,29,97,7669,10357] .L))))))))))) (by decide +kernel)
private theorem p376 : G l298 l300 2097153 := B 4194271 (by decide) p374 p375
private theorem p377 : G l298 l297 2097153 := B 3145721 (by decide) p373 p376
private theorem p378 : G l298 l297 1048577 := W [3,5,7,71] (by decide +kernel) p377
private theorem p379 : G l271 l303 1048577 := L (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,41] (.W 8388609 [3,5,7,47] (.W 16777217 [3,11,19,113,1447] (.B 33554167 (.W 33554433 [3,7,31,79] .L) (.W 33554433 [3,7,31,79] .L))))) (.W 4194305 [3,5,41] (.W 8388609 [3,5,47] (.W 16777217 [3,11,19,71,113,1447] .L)))) (.B 3844391 (.B 4194271 (.W 4194305 [3,5,41] (.W 8388609 [3,5,7,47] (.B 15377563 (.B 16777183 (.W 16777217 [3,11,113,1447] (.B 33554167 (.W 33554433 [3,5,7,31] .L) (.W 33554433 [3,5,7,31] .L))) (.W 16777217 [3,11,113,1447] (.B 33554167 (.W 33554433 [3,5,7,31] .L) (.W 33554433 [3,5,7,31] .L)))) (.B 16777183 (.W 16777217 [3,11,113,1447] (.B 33554167 (.W 33554433 [3,5,7,31] .L) (.W 33554433 [3,5,7,31] .L))) (.W 16777217 [3,11,113,1447] (.B 33554167 (.W 33554433 [3,7,31] .L) (.W 33554433 [3,7,31] .L))))))) (.W 4194305 [3,5,41] (.W 8388609 [3,5,47] (.B 15377563 (.B 16777183 (.W 16777217 [3,11,71,113,1447] (.B 33292033 .L (.W 33554433 [3,5,7,31] .L))) (.W 16777217 [3,11,71,113,1447] .L)) (.B 16777183 (.W 16777217 [3,11,71,113,1447] .L) (.W 16777217 [3,11,71,113,1447] .L)))))) (.B 4194271 (.W 4194305 [3,5,11,13,17,41] (.W 8388609 [3,5,7,23,29,47,73,113,131] (.B 13838207 (.B 16777183 (.W 16777217 [3,113,1447] (.B 33554167 (.W 33554433 [3,5,31,79] .L) (.W 33554433 [3,5,31,79] .L))) (.W 16777217 [3,113,1447] .L)) (.B 15377567 (.B 16777183 (.W 16777217 [3,11,113,1447] (.B 33554167 (.W 33554433 [3,5,7,31] .L) (.W 33554433 [3,5,7,31] .L))) (.W 16777217 [3,11,113,1447] .L)) (.B 16777183 (.W 16777217 [3,7,11,23,113,1447] (.B 33554167 (.W 33554433 [3,5,7,19,31,59,79] .L) (.W 33554433 [3,5,7,19,31,59,79] .L))) (.W 16777217 [3,7,11,23,47,113,1447] (.B 33554167 (.W 33554433 [3,5,7,19,31,59,79] .L) (.W 33554433 [3,5,7,19,31,59,79] .L)))))))) (.W 4194305 [3,5,11,13,17,41] (.W 8388609 [3,5,23,29,47,73,113,131,1873] (.B 13838207 (.B 16777183 (.W 16777217 [3,71,113,1447] .L) (.W 16777217 [3,71,113,1447] .L)) (.B 15377567 (.B 16777183 (.W 16777217 [3,11,71,113,1447] .L) (.W 16777217 [3,11,71,113,1447] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,23,71,113,1447] .L) (.W 16777217 [3,5,7,11,23,47,71,113,1447] .L)))))))))) (by decide +kernel)
private theorem p380 : G l271 l297 1048577 := B 1281463 (by decide) p378 p379
private theorem p381 : G l271 l287 1048577 := B 1153183 (by decide) p372 p380
private theorem p382 : G l271 l287 524289 := W [3,13,17] (by decide +kernel) p381
private theorem p383 : G l271 l266 524289 := B 1048573 (by decide) p362 p382
private theorem p384 : G l271 l266 262145 := W [3,5] (by decide +kernel) p383
private theorem p385 : G l270 l304 262145 := L (.W 524289 [3,5] (.W 1048577 [3,13,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13,41] (.W 8388609 [3,5,7,17,19,29,47,73] (.W 16777217 [3,5,7,11,13,23,113,1447] .L))) (.W 4194305 [3,5,11,13,41] (.W 8388609 [3,5,17,19,29,47,73,1873] (.W 16777217 [3,5,7,11,13,23,71,113,1447] .L))))) (.W 2097153 [3,5,7,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5,41] (.W 8388609 [3,7,47] .L)) (.W 4194305 [3,5,41] (.W 8388609 [3,47] .L))) (.B 4194271 (.W 4194305 [3,5,11,13,41] (.W 8388609 [3,5,7,19,29,47,73,131] .L)) (.W 4194305 [3,5,11,13,41] (.W 8388609 [3,5,19,29,47,73,131,1873] .L)))))) (.B 1281463 (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13,17,41] (.W 8388609 [3,5,7,17,29,47,73,113] .L)) (.W 4194305 [3,5,11,13,17,41] (.W 8388609 [3,5,17,29,47,73,113,1873] .L)))) (.W 2097153 [3,5,7,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5,41] (.W 8388609 [3,5,7,47] .L)) (.W 4194305 [3,5,41] (.W 8388609 [3,5,47] .L))) (.B 4194271 (.W 4194305 [3,5,11,13,17,41] (.W 8388609 [3,5,7,29,47,73,113,131] .L)) (.W 4194305 [3,5,11,13,17,41] (.W 8388609 [3,5,29,47,73,113,131,1873] .L))))))))) (by decide +kernel)
private theorem p386 : G l270 l266 262145 := B 524287 (by decide) p384 p385
private theorem p387 : G l308 l305 1048577 := L (.B 1281463 (.W 2097153 [3,5,7,13,71] (.B 4194271 (.W 4194305 [3,5,7,11,13] (.B 6291437 (.W 8388609 [3,7,47,137] (.W 16777217 [3,7,13,113] (.B 33554167 (.W 33554433 [3,19,31,761] (.W 67108865 [3,5,17,61] (.W 134217729 [3,7,11,41] .L))) (.W 33554433 [3,19,31,761] (.W 67108865 [3,5,61] (.W 134217729 [3,7,11,41,229] .L)))))) (.W 8388609 [3,5,7,17,19,47,73,137] (.W 16777217 [3,5,7,11,13,23,113] (.B 33554167 (.W 33554433 [3,5,13,17,19,31,97,761] (.B 49938431 (.W 67108865 [3,5,17] .L) (.W 67108865 [3,5,17,23,53,61,83,7669,10357] .L))) (.W 33554433 [3,5,13,17,19,31,97,761] (.B 49938431 (.W 67108865 [3,5] .L) (.W 67108865 [3,5,23,53,61,83,2707,7669,10357] .L)))))))) (.W 4194305 [3,5,7,11,13] (.B 6291437 (.W 8388609 [3,47,137] (.W 16777217 [3,7,13,71,113] (.B 33292033 (.W 33554433 [3,19,31,761] (.W 67108865 [3,5] .L)) (.W 33554433 [3,19,31,761] (.B 67108351 (.W 67108865 [3,5,61] .L) (.W 67108865 [3,5,61] .L)))))) (.W 8388609 [3,5,7,17,19,47,73,137,1873] (.W 16777217 [3,5,7,11,13,23,71,113] (.B 33292033 (.W 33554433 [3,5,13,17,19,31,97,761] .L) (.W 33554433 [3,5,13,17,19,31,97,233,761] .L)))))))) (.W 2097153 [3,5,7,13,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,7,47,137] (.B 15377563 (.W 16777217 [3,13,113] (.B 33554167 (.W 33554433 [3,5,31,761] .L) (.W 33554433 [3,5,31,761] .L))) (.W 16777217 [3,13,113] (.B 33554167 (.W 33554433 [3,5,31,761] .L) (.W 33554433 [3,5,31,761] .L)))))) (.W 4194305 [3,5] (.W 8388609 [3,7,47,137] (.B 15377563 (.W 16777217 [3,13,71,113] .L) (.W 16777217 [3,13,71,113] .L))))) (.B 4194271 (.W 4194305 [3,5,7,11,13] (.B 6291437 (.W 8388609 [3,5,7,47,137] (.W 16777217 [3,13,113] .L)) (.W 8388609 [3,5,7,17,19,47,73,131,137] (.B 15377567 (.W 16777217 [3,13,113] .L) (.W 16777217 [3,5,11,13,23,113] .L))))) (.W 4194305 [3,5,7,11,13] (.B 6291437 (.W 8388609 [3,5,47,137] (.W 16777217 [3,13,71,113] .L)) (.W 8388609 [3,5,7,17,19,47,73,131,137,1873] (.B 15377567 (.W 16777217 [3,13,71,113] .L) (.W 16777217 [3,5,11,13,23,71,113] .L))))))))) (by decide +kernel)
private theorem p388 : G l307 l309 1048577 := L (.B 1281463 (.W 2097153 [3,5,7,13,71] (.B 4194271 (.W 4194305 [3,5,7,11,13,17] (.B 6291437 (.W 8388609 [3,5,7,47,137] (.W 16777217 [3,7,11,113] .L)) (.W 8388609 [3,5,7,17,47,73,113,137] (.B 13838207 (.W 16777217 [3,7,113] .L) (.W 16777217 [3,5,7,11,23,113] .L))))) (.W 4194305 [3,5,7,11,13,17] (.B 6291437 (.W 8388609 [3,5,47,137] (.W 16777217 [3,7,11,71,113] .L)) (.W 8388609 [3,5,7,17,47,73,113,137,1873] (.B 13838207 (.W 16777217 [3,7,71,113] .L) (.W 16777217 [3,5,7,11,23,71,113] .L))))))) (.W 2097153 [3,5,7,13,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,5,7,47,137] (.B 15377563 (.W 16777217 [3,11,113] .L) (.W 16777217 [3,11,113] .L)))) (.W 4194305 [3,5] (.W 8388609 [3,5,7,47,137] .L))) (.B 4194271 (.W 4194305 [3,5,7,11,13,17] (.B 6291437 (.W 8388609 [3,5,7,47,137] (.W 16777217 [3,11,113] .L)) (.W 8388609 [3,5,7,17,47,73,113,131,137] (.B 13838207 .L (.B 15377567 .L (.W 16777217 [3,5,11,23,113] .L)))))) (.W 4194305 [3,5,7,11,13,17] (.B 6291437 (.W 8388609 [3,5,47,137] .L) (.W 8388609 [3,5,7,17,47,73,113,131,137,1873] .L))))))) (by decide +kernel)
private theorem p389 : G l307 l305 1048577 := B 1153183 (by decide) p387 p388
private theorem p390 : G l307 l305 524289 := W [3,13,17] (by decide +kernel) p389
private theorem p391 : G l306 l310 524289 := L (.W 1048577 [3,13,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,13,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,7,47,137] (.W 16777217 [3,7,13,19,113] .L))) (.W 4194305 [3,5] (.W 8388609 [3,47,137] (.W 16777217 [3,7,13,19,71,113] .L)))) (.B 4194271 (.W 4194305 [3,5,7,11,13] (.W 8388609 [3,5,7,17,19,23,47,73,137] (.B 16777183 (.W 16777217 [3,5,7,11,13,23,113] .L) (.W 16777217 [3,5,7,11,13,23,47,113] .L)))) (.W 4194305 [3,5,7,11,13] (.W 8388609 [3,5,17,19,23,47,73,137,1873] (.B 16777183 (.W 16777217 [3,5,7,11,13,23,71,113] .L) (.W 16777217 [3,5,7,11,13,23,47,71,113] .L))))))) (.W 2097153 [3,5,7,13,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,5,7,47,137] (.W 16777217 [3,13,19,113] .L))) (.W 4194305 [3,5] (.W 8388609 [3,5,47,137] .L))) (.B 3844391 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,7,47,137] (.B 15377563 (.B 16777183 (.W 16777217 [3,13,113] .L) (.W 16777217 [3,13,113] .L)) (.B 16777183 (.W 16777217 [3,13,113] .L) (.W 16777217 [3,13,113] .L))))) (.W 4194305 [3,5] (.W 8388609 [3,47,137] .L))) (.B 4194271 (.W 4194305 [3,5,7,11,13] (.W 8388609 [3,5,7,17,19,23,47,73,131,137] (.B 15377567 .L (.B 16777183 (.W 16777217 [3,5,11,13,23,113] .L) (.W 16777217 [3,5,11,13,23,47,113] .L))))) (.W 4194305 [3,5,7,11,13] (.W 8388609 [3,5,17,19,23,47,73,131,137,1873] .L))))))) (.B 1281463 (.W 2097153 [3,5,7,13,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,5,7,47,137] (.W 16777217 [3,7,11,19,113] .L))) (.W 4194305 [3,5] (.W 8388609 [3,5,47,137] .L))) (.B 4194271 (.W 4194305 [3,5,7,11,13,17] (.W 8388609 [3,5,7,17,23,47,73,113,137] .L)) (.W 4194305 [3,5,7,11,13,17] (.W 8388609 [3,5,17,23,47,73,113,137,1873] .L))))) (.W 2097153 [3,5,7,13,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,5,7,47,137] .L)) (.W 4194305 [3,5] (.W 8388609 [3,5,47,137] .L))) (.B 3844391 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,5,7,47,137] .L)) (.W 4194305 [3,5] (.W 8388609 [3,5,47,137] .L))) (.B 4194271 (.W 4194305 [3,5,7,11,13,17] (.W 8388609 [3,5,7,17,23,47,73,113,131,137] .L)) (.W 4194305 [3,5,7,11,13,17] (.W 8388609 [3,5,17,23,47,73,113,131,137,1873] .L))))))))) (by decide +kernel)
private theorem p392 : G l306 l305 524289 := B 1048573 (by decide) p390 p391
private theorem p393 : G l306 l305 262145 := W [3,5] (by decide +kernel) p392
private theorem p394 : G l269 l311 262145 := L (.W 524289 [3,5] (.W 1048577 [3,13,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,13,71] (.B 4194271 (.W 4194305 [3,5,7,11,13] (.W 8388609 [3,5,7,17,19,47,73,137] .L)) (.W 4194305 [3,5,7,11,13] (.W 8388609 [3,5,17,19,47,73,137,1873] .L)))) (.W 2097153 [3,5,7,13,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13] .L) (.W 4194305 [3,5,7,11,13] .L))))) (.B 1281463 (.W 2097153 [3,5,7,13,71] (.B 4194271 (.W 4194305 [3,5,7,11,13,17] .L) (.W 4194305 [3,5,7,11,13,17] .L))) (.W 2097153 [3,5,7,13,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13,17] .L) (.W 4194305 [3,5,7,11,13,17] .L)))))))) (by decide +kernel)
private theorem p395 : G l269 l305 262145 := B 524287 (by decide) p393 p394
private theorem p396 : G l269 l266 262145 := B 524221 (by decide) p386 p395
private theorem p397 : G l269 l266 131073 := W [3,5,11] (by decide +kernel) p396
private theorem p398 : G l316 l312 1048577 := L (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13] (.B 6291437 (.W 8388609 [3,7,47] .L) (.W 8388609 [3,5,7,17,19,47,73] .L))) (.W 4194305 [3,5,11,13] (.B 6291437 (.W 8388609 [3,47] .L) (.W 8388609 [3,5,7,17,19,47,73,1873] .L))))) (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13] (.B 6290681 (.W 8388609 [3,7,47] .L) (.B 6291437 (.W 8388609 [3,5,7,47] .L) (.W 8388609 [3,5,7,17,19,47,73] .L)))) (.W 4194305 [3,5,11,13] (.B 6290681 (.W 8388609 [3,7,47] .L) (.B 6291437 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,7,17,19,47,73,1873] .L))))))) (.B 2096893 (.W 2097153 [3,5,7,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,7,47] .L)) (.W 4194305 [3,5] (.W 8388609 [3,7,47] .L))) (.B 4194271 (.W 4194305 [3,5,11,13] (.B 6291437 (.W 8388609 [3,5,7,47] .L) (.W 8388609 [3,5,7,19,47,73,131] .L))) (.W 4194305 [3,5,11,13] (.B 6291437 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,7,19,47,73,131,1873] .L)))))) (.W 2097153 [3,5,7,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,5,7,47] .L)) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13] (.B 6290681 .L (.B 6291437 .L (.W 8388609 [3,5,7,19,47,73,131] .L)))) (.W 4194305 [3,5,11,13] (.B 6290681 .L (.B 6291437 .L (.W 8388609 [3,5,7,19,47,73,131,1873] .L))))))))) (by decide +kernel)
private theorem p399 : G l315 l317 1048577 := L (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13,17] (.B 6291437 (.W 8388609 [3,5,7,47] .L) (.W 8388609 [3,5,7,17,47,73,113] .L))) (.W 4194305 [3,5,11,13,17] (.B 6291437 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,7,17,47,73,113,1873] .L))))) (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13,17] (.B 6290681 .L (.B 6291437 .L (.W 8388609 [3,5,7,17,47,73,113] .L)))) (.W 4194305 [3,5,11,13,17] .L)))) (.B 2096893 (.W 2097153 [3,5,7,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L)))) (.W 2097153 [3,5,7,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L)))))) (by decide +kernel)
private theorem p400 : G l315 l312 1048577 := B 1153183 (by decide) p398 p399
private theorem p401 : G l315 l312 524289 := W [3,13,17] (by decide +kernel) p400
private theorem p402 : G l319 l318 1048577 := L (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] (.W 8388609 [3,7,47] .L)) (.W 4194305 [3,5] (.W 8388609 [3,47] .L))) (.B 4194271 (.W 4194305 [3,5,11,13] (.W 8388609 [3,5,7,17,19,23,47,73] .L)) (.W 4194305 [3,5,11,13] (.W 8388609 [3,5,17,19,23,47,73,1873] .L))))) (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13] (.B 6290681 .L (.W 8388609 [3,5,7,17,19,23,47,73] .L))) (.W 4194305 [3,5,11,13] .L))))) (.B 2096893 (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13] .L) (.W 4194305 [3,5,11,13] .L))))) (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13] .L) (.W 4194305 [3,5,11,13] .L))))))) (by decide +kernel)
private theorem p403 : G l314 l320 1048577 := L (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L)))) (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L))))) (.B 2096893 (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L))))) (.W 2097153 [3,5,7,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L))))))) (by decide +kernel)
private theorem p404 : G l314 l318 1048577 := B 1153183 (by decide) p402 p403
private theorem p405 : G l314 l318 524289 := W [3,13,17] (by decide +kernel) p404
private theorem p406 : G l314 l312 524289 := B 1048573 (by decide) p401 p405
private theorem p407 : G l313 l321 524289 := L (.B 1048573 (.W 1048577 [3,13,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,23,71] (.B 4194271 (.W 4194305 [3,5,7,11,13,61] (.B 6291437 .L (.W 8388609 [3,5,7,13,17,19,47,73,829] .L))) (.W 4194305 [3,5,7,11,13,61] .L))) (.W 2097153 [3,5,7,23,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13,61] .L) (.W 4194305 [3,5,7,11,13,61] .L))))) (.B 1281463 (.W 2097153 [3,5,7,23,71] (.B 4194271 (.W 4194305 [3,5,7,11,13,17,61] .L) (.W 4194305 [3,5,7,11,13,17,61] .L))) (.W 2097153 [3,5,7,23,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13,17,61] .L) (.W 4194305 [3,5,7,11,13,17,61] .L))))))) (.W 1048577 [3,13,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,23,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13,61] .L) (.W 4194305 [3,5,7,11,13,61] .L)))) (.W 2097153 [3,5,7,23,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13,61] .L) (.W 4194305 [3,5,7,11,13,61] .L)))))) (.B 1281463 (.W 2097153 [3,5,7,23,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13,17,61] .L) (.W 4194305 [3,5,7,11,13,17,61] .L)))) (.W 2097153 [3,5,7,23,71] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13,17,61] .L) (.W 4194305 [3,5,7,11,13,17,61] .L))))))))) (by decide +kernel)
private theorem p408 : G l313 l312 524289 := B 1048447 (by decide) p406 p407
private theorem p409 : G l313 l312 262145 := W [3,5] (by decide +kernel) p408
private theorem p410 : G l268 l322 262145 := L (.W 524289 [3,5] (.B 1048447 (.W 1048577 [3,13,17] (.B 1153183 (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13] .L) (.W 4194305 [3,5,11,13] .L))) (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13] .L) (.W 4194305 [3,5,11,13] .L)))) (.B 2096893 (.W 2097153 [3,5,7,71] (.B 3844391 (.B 4194271 (.W 4194305 [3,5] .L) (.W 4194305 [3,5] .L)) (.B 4194271 (.W 4194305 [3,5,11,13] .L) (.W 4194305 [3,5,11,13] .L)))) (.W 2097153 [3,5,7,71] (.B 3844391 .L (.B 4194271 (.W 4194305 [3,5,11,13] .L) (.W 4194305 [3,5,11,13] .L)))))) (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L))) (.W 2097153 [3,5,7,71] (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L)))) (.B 2096893 (.W 2097153 [3,5,7,71] (.B 3844391 .L (.B 4194271 (.W 4194305 [3,5,11,13,17] .L) (.W 4194305 [3,5,11,13,17] .L)))) (.W 2097153 [3,5,7,71] .L))))) (.W 1048577 [3,13,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,23,71] (.B 4194271 (.W 4194305 [3,5,7,11,13,61] .L) (.W 4194305 [3,5,7,11,13,61] .L))) (.W 2097153 [3,5,7,23,71] .L)) (.B 1281463 (.W 2097153 [3,5,7,23,71] .L) (.W 2097153 [3,5,7,23,71] .L)))))) (by decide +kernel)
private theorem p411 : G l268 l312 262145 := B 524287 (by decide) p409 p410
private theorem p412 : G l268 l312 131073 := W [3,5,11] (by decide +kernel) p411
private theorem p413 : G l268 l266 131073 := B 262111 (by decide) p397 p412
private theorem p414 : G l325 l323 262145 := L (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,71] (.B 2562943 (.B 4194271 (.W 4194305 [3,5,11,13,41] .L) (.W 4194305 [3,5,11,13,41] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,41] .L) (.W 4194305 [3,5,11,13,41] .L)))) (.W 2097153 [3,5,7,71] (.B 2562943 (.B 4194271 (.W 4194305 [3,5,11,13,17,41] .L) (.W 4194305 [3,5,11,13,17,41] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17,41] .L) (.W 4194305 [3,5,11,13,17,41] .L)))))) (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,71] (.B 2562943 (.B 3145721 (.B 4194271 (.W 4194305 [3,5,41] .L) (.W 4194305 [3,5,41] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,41] .L) (.W 4194305 [3,5,11,13,41] .L))) (.B 3145721 (.B 4194271 (.W 4194305 [3,5,41] .L) (.W 4194305 [3,5,41] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,41] .L) (.W 4194305 [3,5,11,13,41] .L))))) (.W 2097153 [3,5,7,71] (.B 2562943 (.B 3145721 (.B 4194271 (.W 4194305 [3,5,41] .L) (.W 4194305 [3,5,41] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17,41] .L) (.W 4194305 [3,5,11,13,17,41] .L))) (.B 3145721 (.B 4194271 (.W 4194305 [3,5,41] .L) (.W 4194305 [3,5,41] .L)) (.B 4194271 (.W 4194305 [3,5,11,13,17,41] .L) (.W 4194305 [3,5,11,13,17,41] .L))))))))) (.W 524289 [3,5] (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L))))) (by decide +kernel)
private theorem p415 : G l324 l326 262145 := L (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,13,71] (.B 2562943 (.B 4194271 (.W 4194305 [3,5,7,11,13] .L) (.W 4194305 [3,5,7,11,13] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13] .L) (.W 4194305 [3,5,7,11,13] .L)))) (.W 2097153 [3,5,7,13,71] (.B 2562943 (.B 4194271 (.W 4194305 [3,5,7,11,13,17] .L) (.W 4194305 [3,5,7,11,13,17] .L)) (.B 4194271 (.W 4194305 [3,5,7,11,13,17] .L) (.W 4194305 [3,5,7,11,13,17] .L)))))) (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,13,71] (.B 2562943 (.B 3145721 .L (.B 4194271 (.W 4194305 [3,5,7,11,13] .L) (.W 4194305 [3,5,7,11,13] .L))) (.B 3145721 .L (.B 4194271 (.W 4194305 [3,5,7,11,13] .L) (.W 4194305 [3,5,7,11,13] .L))))) (.W 2097153 [3,5,7,13,71] .L))))) (.W 524289 [3,5] (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,13,71] .L))))) (by decide +kernel)
private theorem p416 : G l324 l323 262145 := B 524221 (by decide) p414 p415
private theorem p417 : G l324 l323 131073 := W [3,5,11] (by decide +kernel) p416
private theorem p418 : G l267 l327 131073 := L (.W 262145 [3,5,11] (.B 524287 (.W 524289 [3,5] (.B 1048447 (.B 1048573 (.W 1048577 [3,5,13,17] (.B 1153183 (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)))) (.W 1048577 [3,5,13,17] (.B 1153183 (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L))))) (.B 1048573 (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,23,71] .L) (.W 2097153 [3,5,7,23,71] .L))) (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,23,71] .L) (.W 2097153 [3,5,7,23,71] .L)))))) (.W 524289 [3,5] (.B 1048447 (.W 1048577 [3,5,13,17] (.B 1153183 (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)))) (.W 1048577 [3,5,13,17] (.B 1153183 (.W 2097153 [3,5,7,23,71] .L) (.W 2097153 [3,5,7,23,71] .L))))))) (by decide +kernel)
private theorem p419 : G l267 l323 131073 := B 262111 (by decide) p417 p418
private theorem p420 : G l267 l266 131073 := B 160183 (by decide) p413 p419
private theorem p421 : G l267 l266 65537 := W [3] (by decide +kernel) p420
private theorem p422 : G l330 l328 131073 := L (.W 262145 [3,5] (.B 524221 (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,71] (.W 4194305 [3,5,11,13,41] .L)) (.W 2097153 [3,5,7,71] (.B 3844391 .L (.W 4194305 [3,5,11,13,41] .L)))) (.B 1281463 (.W 2097153 [3,5,7,71] (.W 4194305 [3,5,11,13,17,41] .L)) (.W 2097153 [3,5,7,71] .L)))) (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,71] (.B 3145721 .L (.W 4194305 [3,5,11,13,41] .L))) (.W 2097153 [3,5,7,71] .L)) (.B 1281463 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)))))) (.W 524289 [3,5] (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 1281463 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)))))) (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,13,71] .L)) (.B 1281463 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,13,71] .L)))) (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,13,71] .L)) (.B 1281463 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,13,71] .L)))))) (.W 524289 [3,5] (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,13,71] .L)) (.B 1281463 (.W 2097153 [3,5,7,13,71] .L) (.W 2097153 [3,5,7,13,71] .L)))))))) (by decide +kernel)
private theorem p423 : G l329 l331 131073 := L (.W 262145 [3,5] (.B 524287 (.W 524289 [3,5] (.B 1048447 (.B 1048573 (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L))) (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L))))) (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L))) (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)) (.B 2096893 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L)))))) (.B 1048573 (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,23,71] .L) (.W 2097153 [3,5,7,23,71] .L)) (.B 1281463 (.W 2097153 [3,5,7,23,71] .L) (.W 2097153 [3,5,7,23,71] .L)))) (.W 1048577 [3,17] (.B 1153183 (.B 1281463 (.W 2097153 [3,5,7,23,71] .L) (.W 2097153 [3,5,7,23,71] .L)) (.B 1281463 (.W 2097153 [3,5,7,23,71] .L) (.W 2097153 [3,5,7,23,71] .L))))))) (.W 524289 [3,5] (.B 1048447 (.W 1048577 [3,17] .L) (.W 1048577 [3,17] .L))))) (by decide +kernel)
private theorem p424 : G l329 l328 131073 := B 262111 (by decide) p422 p423
private theorem p425 : G l192 l332 131073 := L (.B 262111 (.W 262145 [3,5] (.B 524221 (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,5,17] (.B 1153183 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L))) (.W 1048577 [3,5,17] (.B 1153183 (.W 2097153 [3,5,7,71] .L) (.W 2097153 [3,5,7,71] .L))))) (.W 524289 [3,5] (.W 1048577 [3,5,17] .L))) (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,5,17] .L) (.W 1048577 [3,5,17] .L))) (.W 524289 [3,5] (.W 1048577 [3,5,17] .L))))) (.W 262145 [3,5] (.B 524287 (.W 524289 [3,5] (.B 1048447 (.B 1048573 (.W 1048577 [3,5,17] .L) (.W 1048577 [3,5,17] .L)) (.B 1048573 (.W 1048577 [3,5,17] .L) (.W 1048577 [3,5,17] .L)))) (.W 524289 [3,5] (.B 1048447 (.W 1048577 [3,5,17] .L) (.W 1048577 [3,5,17] .L)))))) (by decide +kernel)
private theorem p426 : G l192 l328 131073 := B 160183 (by decide) p424 p425
private theorem p427 : G l192 l328 65537 := W [3] (by decide +kernel) p426
private theorem p428 : G l192 l266 65537 := B 131071 (by decide) p421 p427
private theorem p429 : G l192 l190 65537 := B 72073 (by decide) p343 p428
private theorem p430 : G l192 l190 32769 := W [3,5,7] (by decide +kernel) p429
private theorem p431 : G l337 l333 131073 := L .U (by decide +kernel)
private theorem p432 : G l339 l338 131073 := L .U (by decide +kernel)
private theorem p433 : G l343 l340 524289 := L .U (by decide +kernel)
private theorem p434 : G l345 l344 1048577 := L .U (by decide +kernel)
private theorem p435 : G l347 l346 2097153 := L .U (by decide +kernel)
private theorem p436 : G l349 l348 2097153 := L .U (by decide +kernel)
private theorem p437 : G l351 l350 2097153 := L .U (by decide +kernel)
private theorem p438 : G l353 l352 2097153 := L .U (by decide +kernel)
private theorem p439 : G l355 l354 4194305 := L .U (by decide +kernel)
private theorem p440 : G l358 l356 8388609 := L .U (by decide +kernel)
private theorem p441 : G l360 l359 16777217 := L .U (by decide +kernel)
private theorem p442 : G l362 l361 16777217 := L (.W 33554433 [3,29,31,1259] (.B 67108351 .U (.W 67108865 [3,5,47] (.B 123021307 (.W 134217729 [3,5,7,349] (.W 268435457 [3,5,7,11,239] (.W 536870913 [3,5,7,29,233] (.W 1073741825 [3,5,7,19,8941] (.B 2042610463 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,17,59,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,17,59] .L))) (.B 2147483647 (.W 2147483649 [3,5,19] (.W 4294967297 [3,5,13,17,59,9241] .L)) (.W 2147483649 [3,5,19] (.W 4294967297 [3,5,13,17,59] .L)))))))) (.W 134217729 [3,5,7,349] (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,11,29,233] (.W 1073741825 [3,5,7,19,8941] (.B 2042610463 .L (.B 2147483647 (.W 2147483649 [3,5,7,19] .L) (.W 2147483649 [3,5,7,19] .L))))))))))) (by decide +kernel)
private theorem p443 : G l366 l363 134217729 := L (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,7,233,307] (.W 1073741825 [3,5,7,19,29] (.B 2147483647 (.W 2147483649 [3,5,19] (.W 4294967297 [3,5,13,17,59,9241] (.B 8170488607 (.B 8588877823 (.W 8589934593 [3,7] (.W 17179869185 [3,5,11,59,31189] (.W 34359738369 [3,5,31] .L))) (.W 8589934593 [3,7] (.W 17179869185 [3,5,11,59,31189] (.W 34359738369 [3,5,31] .L)))) (.B 8588877823 (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,59,31189] (.W 34359738369 [3,5,7,31] .L))) (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,59,61,31189] (.W 34359738369 [3,5,7,31] .L))))))) (.W 2147483649 [3,5,19] (.W 4294967297 [3,5,13,17,59] (.B 8170488607 (.B 8588877823 (.W 8589934593 [3,7] (.W 17179869185 [3,5,11,59,31189] .L)) (.W 8589934593 [3,7] (.W 17179869185 [3,11,59,31189] .L))) (.B 8588877823 (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,59,31189] .L)) (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,59,61,31189] .L))))))))) (.W 536870913 [3,7,233,307] (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,5,7,19] (.W 4294967297 [3,5,13,17,59,9241] (.B 8170488607 (.B 8588877823 (.W 8589934593 [3,7,761] .L) (.W 8589934593 [3,7,761] .L)) (.B 8588877823 (.W 8589934593 [3,7,761] .L) (.W 8589934593 [3,7,761] .L))))) (.W 2147483649 [3,5,7,19] (.W 4294967297 [3,5,13,17,59] (.B 8170488607 (.B 8588877823 (.W 8589934593 [3,7,761] .L) (.W 8589934593 [3,7,761] .L)) (.B 8588877823 (.W 8589934593 [3,7,761] .L) (.W 8589934593 [3,7,761] .L)))))))))) (by decide +kernel)
private theorem p444 : G l368 l367 134217729 := L (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,7,29,233] (.W 1073741825 [3,5,7,19,29] (.B 2147483647 (.W 2147483649 [3,5,19] (.W 4294967297 [3,5,17,41,59,9241] (.B 8170488607 (.B 8588877823 (.W 8589934593 [3,7] (.W 17179869185 [3,5,11,29,59] (.W 34359738369 [3,5,31] .L))) (.W 8589934593 [3,7] (.W 17179869185 [3,5,11,29,59] .L))) (.B 8588877823 (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,29,59] (.W 34359738369 [3,5,7,31] .L))) (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,29,59,61] .L)))))) (.W 2147483649 [3,5,19] (.W 4294967297 [3,5,17,41,59] (.B 8170488607 (.B 8588877823 (.W 8589934593 [3,7] (.W 17179869185 [3,5,11,29,59] .L)) (.W 8589934593 [3,7] (.W 17179869185 [3,11,29,59] .L))) (.B 8588877823 (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,29,59] .L)) (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,29,59,61] .L))))))))) (.W 536870913 [3,7,29,233] (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,5,7,19] (.W 4294967297 [3,5,17,41,59,9241] (.B 8170488607 (.B 8588877823 (.W 8589934593 [3,7,761] .L) (.W 8589934593 [3,7,761] .L)) (.B 8588877823 (.W 8589934593 [3,7,761] .L) (.W 8589934593 [3,7,761] .L))))) (.W 2147483649 [3,5,7,19] (.W 4294967297 [3,5,17,41,59] (.B 8170488607 .L (.B 8588877823 (.W 8589934593 [3,7,761] .L) (.W 8589934593 [3,7,761] .L)))))))))) (by decide +kernel)
private theorem p445 : G l370 l369 268435457 := L (.B 536866807 (.W 536870913 [3,7,29,233,307] (.W 1073741825 [3,5,19,29] (.B 2147483647 (.W 2147483649 [3,5,19,137] (.W 4294967297 [3,5,59,9241] (.B 8170488607 (.W 8589934593 [3,7,3109] .L) (.W 8589934593 [3,7,3109] .L)))) (.W 2147483649 [3,5,19,137] (.W 4294967297 [3,5,59] (.B 8170488607 (.W 8589934593 [3,7,3109] .L) (.W 8589934593 [3,7,3109] .L))))))) (.W 536870913 [3,7,29,233,307] (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,7,19,137] (.W 4294967297 [3,5,59,9241] .L)) (.W 2147483649 [3,5,7,19,137] (.W 4294967297 [3,5,59] .L)))))) (by decide +kernel)
private theorem p446 : G l365 l371 268435457 := L (.B 536866807 (.W 536870913 [3,5,7,29,31,47,233,307] (.B 805304831 (.W 1073741825 [3,7,19,29] (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,17,9241] (.B 8588877823 (.W 8589934593 [3,7] .L) (.W 8589934593 [3,7] .L)))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,17] .L)))) (.W 1073741825 [3,5,7,13,19,29,37,677,51349] (.B 1531966613 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5] .L))) (.B 2147483647 (.W 2147483649 [3,5,13,19,23,157,3929] (.B 3063933227 (.W 4294967297 [3,5,9241] .L) (.B 3221219327 (.W 4294967297 [3,5,17,9241] .L) (.B 3936681887 (.W 4294967297 [3,5,17,59,9241] .L) (.W 4294967297 [3,5,11,17,23,43,59,431,691,9241] .L))))) (.W 2147483649 [3,5,13,19,23,157,3929] (.B 3063933227 (.W 4294967297 [3,5] .L) (.B 3221219327 (.W 4294967297 [3,5,17] .L) (.B 3936681887 (.W 4294967297 [3,5,17,59] .L) (.W 4294967297 [3,5,11,17,23,43,59,431,691] .L)))))))))) (.W 536870913 [3,5,7,29,31,47,233,307] (.B 805300211 (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,5,19] (.W 4294967297 [3,5,7,17,59,9241] .L)) (.W 2147483649 [3,5,19] (.W 4294967297 [3,5,7,17,59] .L)))) (.B 805304831 (.W 1073741825 [3,7,19] (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,7,17,9241] .L)) (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,7,17] .L)))) (.W 1073741825 [3,5,7,13,19,37,677,51349] (.B 1531966613 (.B 2147483647 (.W 2147483649 [5,7] (.W 4294967297 [3,9241] .L)) (.W 2147483649 [5,7] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,13,19,23,71,157,3929] (.B 3063933227 (.W 4294967297 [3,9241] .L) (.B 3221219327 (.W 4294967297 [3,5,17,9241] .L) (.B 3936681887 (.W 4294967297 [3,5,17,59,9241] .L) (.W 4294967297 [3,5,11,17,23,43,59,73,431,9241] .L))))) (.W 2147483649 [3,5,7,13,19,23,71,157,3929] (.B 3063933227 .L (.B 3221219327 (.W 4294967297 [3,5,17] .L) (.B 3936681887 (.W 4294967297 [3,5,17,59] .L) (.W 4294967297 [3,5,11,17,23,43,59,73,431] .L)))))))))))) (by decide +kernel)
private theorem p447 : G l365 l369 268435457 := B 402603647 (by decide) p445 p446
private theorem p448 : G l365 l369 134217729 := W [3,5,7,29,1223,1319,4219] (by decide +kernel) p447
private theorem p449 : G l365 l367 134217729 := B 246042617 (by decide) p444 p448
private theorem p450 : G l365 l363 134217729 := B 230956007 (by decide) p443 p449
private theorem p451 : G l365 l363 67108865 := W [3,5,7,17,31,139,17291] (by decide +kernel) p450
private theorem p452 : G l365 l363 33554433 := W [3,5,13,19,47,61,7669] (by decide +kernel) p451
private theorem p453 : G l364 l372 33554433 := L (.W 67108865 [3,5,13,19,47,61,97,7669] (.W 134217729 [3,5,7,17,139,349,17291] (.B 230956007 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,233,307] (.W 1073741825 [3,5,7,19,8941] .L))) (.B 246042617 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,29,233] (.W 1073741825 [3,5,7,19,8941] .L))) (.W 268435457 [3,5,7,11,29,1223,1319,4219] (.B 402603647 (.W 536870913 [3,5,7,29,233,307] (.W 1073741825 [3,5,19,8941] .L)) (.B 402650111 (.W 536870913 [3,7,29,233,307] (.W 1073741825 [3,5,7,19] .L)) (.W 536870913 [3,5,7,29,31,47,233,307,14821] (.B 805304831 (.W 1073741825 [3,7,19,8941] .L) (.W 1073741825 [3,5,7,13,19,37,677,4297,8941,51349] .L)))))))))) (by decide +kernel)
private theorem p454 : G l364 l363 33554433 := B 67108351 (by decide) p452 p453
private theorem p455 : G l357 l373 33554433 := L (.B 67108351 (.W 67108865 [3,5,13,19,47,61,7669] (.B 117014411 (.W 134217729 [3,5,7,31] (.W 268435457 [3,7] (.B 468057643 (.B 536866807 (.W 536870913 [3,7,29,233] (.W 1073741825 [3,5,29] .L)) (.W 536870913 [3,7,29,233] (.W 1073741825 [3,5] .L))) (.B 536866807 (.W 536870913 [3,7,29,233] (.W 1073741825 [3,5,29] .L)) (.W 536870913 [3,7,29,233] (.W 1073741825 [3,5] .L)))))) (.W 134217729 [3,5,7,13,17,31,139,17291] (.B 230956007 (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,7,233,251] (.W 1073741825 [3,5,7,19,23,29] .L)) (.W 536870913 [3,7,233,251] (.W 1073741825 [3,5,7,19,23] .L)))) (.W 268435457 [3,5,7,29,839,1223,1319,4219] (.B 402603647 (.B 536866807 (.W 536870913 [3,7,29,233,251] (.W 1073741825 [3,5,19,23,29] .L)) (.W 536870913 [3,7,29,233,251] (.W 1073741825 [3,5,19,23] .L))) (.B 536866807 (.W 536870913 [3,5,7,17,19,29,31,47,233,251] (.B 805304831 (.W 1073741825 [3,7,19,23,29] .L) (.W 1073741825 [3,5,7,13,19,23,29,37,51349] .L))) (.W 536870913 [3,5,7,17,19,29,31,47,233,251] (.B 805300211 .L (.B 805304831 .L (.W 1073741825 [3,5,7,13,19,23,37,51349] .L))))))))))) (.W 67108865 [3,5,13,19,47,61,97,7669] (.B 117014411 (.W 134217729 [3,5,7] (.W 268435457 [3,7,11] (.B 468057643 (.W 536870913 [3,7,29,233] .L) (.W 536870913 [3,7,29,233] .L)))) (.W 134217729 [3,5,7,13,17,139,349,17291] (.B 230956007 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,233,251] .L)) (.W 268435457 [3,5,7,11,29,839,1223,1319,4219] (.B 402603647 (.W 536870913 [3,5,7,29,233,251] .L) (.B 402650111 (.W 536870913 [3,7,29,233,251] .L) (.W 536870913 [3,5,7,17,19,29,31,47,233,251,14821] .L))))))))) (by decide +kernel)
private theorem p456 : G l357 l363 33554433 := B 41007103 (by decide) p454 p455
private theorem p457 : G l357 l363 16777217 := W [3,5,11,19,29,31,113,233,1259] (by decide +kernel) p456
private theorem p458 : G l357 l361 16777217 := B 30755327 (by decide) p442 p457
private theorem p459 : G l357 l359 16777217 := B 19502401 (by decide) p441 p458
private theorem p460 : G l357 l359 8388609 := W [3,5,7,11,19,31,47,71] (by decide +kernel) p459
private theorem p461 : G l357 l356 8388609 := B 16777183 (by decide) p440 p460
private theorem p462 : G l376 l374 16777217 := L (.W 33554433 [3,5,13,19,29,31,113,233] (.B 67108351 (.W 67108865 [3,5,7,11,2671,7669] (.B 100663097 (.W 134217729 [3,5,7,31] (.B 156019207 (.W 268435457 [3,13] (.B 536866807 (.W 536870913 [3,7,41,43,233] (.W 1073741825 [3,11,29] (.B 2147483647 (.W 2147483649 [3,5,197] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,5,197] .L)))) (.W 536870913 [3,7,41,43,233] (.W 1073741825 [3,11] (.B 2147483647 (.W 2147483649 [3,5,7,197] .L) (.W 2147483649 [3,5,7,197] .L)))))) (.W 268435457 [3,13] (.B 536866807 (.W 536870913 [3,7,43,233] (.W 1073741825 [3,7,11,29] .L)) (.W 536870913 [3,7,43,233] (.W 1073741825 [3,7,11] .L)))))) (.W 134217729 [3,5,7,19,31,17291] (.B 156019207 (.W 268435457 [3,5,13,59,1223,1319] (.B 402603647 (.B 536866807 (.W 536870913 [3,5,41,233] (.W 1073741825 [3,11,29] .L)) (.W 536870913 [3,5,41,233] (.W 1073741825 [3,11] .L))) (.B 536866807 (.W 536870913 [3,5,7,41,43,47,233,2551] (.B 936115241 (.W 1073741825 [3,11,29] .L) (.W 1073741825 [3,5,11,29,113,167,51349] .L))) (.W 536870913 [3,5,7,41,43,47,233,2551] (.B 805300211 (.W 1073741825 [3,11] .L) (.B 936115241 (.W 1073741825 [3,11] .L) (.W 1073741825 [3,5,11,113,167,51349] .L))))))) (.W 268435457 [3,5,13,29,59,1223,1319] (.B 402603647 (.B 536866807 (.W 536870913 [3,5,233] (.W 1073741825 [3,7,11,29] .L)) (.W 536870913 [3,5,233] (.W 1073741825 [3,7,11] .L))) (.B 536866807 (.W 536870913 [3,5,7,11,43,47,233,2551] (.B 936115247 (.W 1073741825 [3,11,29] .L) (.W 1073741825 [3,5,7,11,29,113,167,51349] .L))) (.W 536870913 [3,5,7,11,43,47,233,2551] (.B 805300211 (.W 1073741825 [3,7,11] .L) (.B 936115247 (.W 1073741825 [3,11] .L) (.W 1073741825 [3,5,7,11,113,167,51349] .L))))))))))) (.W 67108865 [3,5,7,11,97,2671,7669] (.B 100663097 (.W 134217729 [3,5,7] (.B 156019207 (.W 268435457 [3,11,13] (.W 536870913 [3,7,41,43,233] (.W 1073741825 [3,11,8941] .L))) (.W 268435457 [3,11,13] (.W 536870913 [3,7,43,233] .L)))) (.W 134217729 [3,5,7,19,17291] (.B 156019207 (.W 268435457 [3,5,11,13,59,1223,1319] (.B 402603647 (.W 536870913 [3,5,41,233] .L) (.B 402650111 (.W 536870913 [3,5,7,41,233] .L) (.W 536870913 [3,5,7,41,43,47,233,2551] .L)))) (.W 268435457 [3,5,11,13,29,59,1223,1319] (.B 402603647 (.W 536870913 [3,5,233] .L) (.B 402650111 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,11,43,47,233,2551] .L)))))))))) (by decide +kernel)
private theorem p463 : G l375 l377 16777217 := L (.B 30755327 (.W 33554433 [3,5,29,31] (.B 67108351 (.W 67108865 [3,7,47] (.B 123021307 (.W 134217729 [3,5,7,19,31] (.W 268435457 [3,5,13,239] (.B 536866807 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L)))) (.W 134217729 [3,5,7,19,31] (.W 268435457 [3,5,13] (.B 536866807 (.W 536870913 [3,5,7,11,233] .L) (.W 536870913 [3,5,7,11,233] .L)))))) (.W 67108865 [3,7,47] (.B 123021307 (.W 134217729 [3,5,7,19,349] (.W 268435457 [3,5,11,13,239] (.W 536870913 [3,5,7,233] .L))) (.W 134217729 [3,5,7,19,349] (.W 268435457 [3,5,11,13] (.W 536870913 [3,5,7,11,233] .L))))))) (.W 33554433 [3,5,11,13,19,29,31,113,233] (.B 41007103 (.B 67108351 (.W 67108865 [3,5,7,13,47,2671,7669] (.B 100663097 (.W 134217729 [3,5,7,31] (.W 268435457 [3,5,13] (.B 536866807 (.W 536870913 [3,5,7,43,233,307] .L) (.W 536870913 [3,5,7,43,233,307] .L)))) (.W 134217729 [3,5,7,19,31,17291] (.B 246042617 (.W 268435457 [3,5,13] (.B 536866807 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L))) (.W 268435457 [3,5,13,59,1223,1319,4219,11287] (.B 402603647 (.B 536866807 (.W 536870913 [3,5,233,307] .L) (.W 536870913 [3,5,233,307] .L)) (.B 536866807 (.W 536870913 [3,5,7,13,31,43,47,233,307,2551] .L) (.W 536870913 [3,5,7,13,31,43,47,233,307,2551] .L)))))))) (.W 67108865 [3,5,7,13,47,97,2671,7669] (.B 100663097 (.W 134217729 [3,5,7,349] (.W 268435457 [3,5,11,13] (.W 536870913 [3,5,7,43,233,307] .L))) (.W 134217729 [3,5,7,19,349,17291] (.B 246042617 (.W 268435457 [3,5,11,13] .L) (.W 268435457 [3,5,11,13,59,1223,1319,4219,11287] (.B 402603647 .L (.B 402650111 .L (.W 536870913 [3,5,7,13,31,43,47,233,307,2551,14821] .L))))))))) (.B 67108351 (.W 67108865 [3,5,7,13,47,2671,7669] (.B 100663097 (.W 134217729 [3,5,7,13,31] (.W 268435457 [3,5,13] .L)) (.B 117014411 (.W 134217729 [3,5,7,19,31] (.W 268435457 [3,13] .L)) (.W 134217729 [3,5,7,13,19,31,17291] (.W 268435457 [3,5,7,13,59,839,1223,1319,4219,11287] .L))))) (.W 67108865 [3,5,7,13,47,97,2671,7669] (.B 100663097 (.W 134217729 [3,5,7,13,349] (.W 268435457 [3,5,11,13] .L)) (.B 117014411 (.W 134217729 [3,5,7,19] (.W 268435457 [3,11,13] .L)) (.W 134217729 [3,5,7,13,19,349,17291] (.W 268435457 [3,5,7,11,13,59,839,1223,1319,4219,11287] .L))))))))) (by decide +kernel)
private theorem p464 : G l375 l374 16777217 := B 19502401 (by decide) p462 p463
private theorem p465 : G l375 l374 8388609 := W [3,5,7,11,17,19,31,71] (by decide +kernel) p464
private theorem p466 : G l342 l378 8388609 := L (.W 16777217 [3,5,7,11,17,19,31,47,71] (.B 19502401 (.W 33554433 [3,5,13,19,29,31,113,233] (.B 67108351 (.W 67108865 [3,5,7,11,19,2671,7669] (.W 134217729 [3,5,7,17,31,17291] (.B 156019207 (.W 268435457 [3,7,13,29,59,1223,1319] .L) (.W 268435457 [3,7,13,29,59,1223,1319] .L)))) (.W 67108865 [3,5,7,11,19,97,2671,7669] (.W 134217729 [3,5,7,17,17291] (.B 156019207 (.W 268435457 [3,5,7,11,13,29,59,1223,1319] .L) (.W 268435457 [3,5,7,11,13,29,59,1223,1319] .L)))))) (.B 30755327 (.W 33554433 [3,29,31] (.B 67108351 (.W 67108865 [3,5,7,47] (.B 123021307 (.W 134217729 [3,5,7,31] (.W 268435457 [3,5,7,13,239] .L)) (.W 134217729 [3,5,7,31] (.W 268435457 [3,5,7,13] .L)))) (.W 67108865 [3,5,7,47] (.B 123021307 (.W 134217729 [3,5,7,349] (.W 268435457 [3,5,7,11,13,239] .L)) (.W 134217729 [3,5,7,349] (.W 268435457 [3,5,7,11,13] .L)))))) (.W 33554433 [3,5,11,13,19,29,31,113,233] (.B 41007103 (.B 67108351 (.W 67108865 [3,5,7,13,19,47,2671,7669] (.W 134217729 [3,5,7,17,31,17291] (.B 246042617 (.W 268435457 [3,5,7,13] .L) (.W 268435457 [3,5,7,13,29,59,1223,1319,4219,11287] .L)))) (.W 67108865 [3,5,7,13,19,47,97,2671,7669] (.W 134217729 [3,5,7,17,349,17291] (.B 246042617 .L (.W 268435457 [3,5,7,11,13,29,59,1223,1319,4219,11287] .L))))) (.B 67108351 (.W 67108865 [3,5,7,13,19,47,2671,7669] (.B 117014411 (.W 134217729 [3,5,7,31] .L) (.W 134217729 [3,5,7,13,17,31,17291] .L))) (.W 67108865 [3,5,7,13,19,47,97,2671,7669] (.B 117014411 (.W 134217729 [3,5,7] .L) (.W 134217729 [3,5,7,13,17,349,17291] .L))))))))) (by decide +kernel)
private theorem p467 : G l342 l374 8388609 := B 16777183 (by decide) p465 p466
private theorem p468 : G l342 l356 8388609 := B 9623167 (by decide) p461 p467
private theorem p469 : G l342 l356 4194305 := W [3,5,23,47,1873] (by decide +kernel) p468
private theorem p470 : G l342 l354 4194305 := B 6290681 (by decide) p439 p469
private theorem p471 : G l342 l354 2097153 := W [3,5,7,11,13,67,113] (by decide +kernel) p470
private theorem p472 : G l342 l352 2097153 := B 4194271 (by decide) p438 p471
private theorem p473 : G l342 l350 2097153 := B 3145721 (by decide) p437 p472
private theorem p474 : G l342 l348 2097153 := B 2562943 (by decide) p436 p473
private theorem p475 : G l342 l346 2097153 := B 2405791 (by decide) p435 p474
private theorem p476 : G l342 l346 1048577 := W [3,7,59,71,1109] (by decide +kernel) p475
private theorem p477 : G l342 l344 1048577 := B 2096893 (by decide) p434 p476
private theorem p478 : G l342 l344 524289 := W [3,5,7,13] (by decide +kernel) p477
private theorem p479 : G l342 l340 524289 := B 1048573 (by decide) p433 p478
private theorem p480 : G l381 l379 2097153 := L .U (by decide +kernel)
private theorem p481 : G l383 l382 2097153 := L .U (by decide +kernel)
private theorem p482 : G l385 l384 2097153 := L .U (by decide +kernel)
private theorem p483 : G l387 l386 4194305 := L .U (by decide +kernel)
private theorem p484 : G l390 l388 16777217 := L .U (by decide +kernel)
private theorem p485 : G l392 l391 16777217 := L (.W 33554433 [3,5,31,1259] (.B 67108351 .U (.W 67108865 [3,11,47] (.B 123021307 (.W 134217729 [3,5,7,11,13,349] (.W 268435457 [3,5,7,11,239] (.W 536870913 [3,5,29,233] (.W 1073741825 [3,5,7,19,8941] (.B 2042610463 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,17,9241,33601] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,17,33601] .L))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,17,9241,33601] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,17,33601] .L)))) (.B 2147205121 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,17,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,17] .L))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,17,19,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,17,19] .L)))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,13,17,9241,33601] .L)) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,13,17,33601] .L))) (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,13,17,19,9241,33601] .L)) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,13,17,19,33601] .L)))))))))) (.W 134217729 [3,5,7,11,13,349] (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,11,29,233] (.W 1073741825 [3,7,19,8941] (.B 2042610463 .L (.B 2147205121 .L (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7,14923] .L) (.W 2147483649 [3,5,7,14923] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,14923] .L) (.W 2147483649 [3,5,7,14923] .L))))))))))))) (by decide +kernel)
private theorem p486 : G l395 l393 33554433 := L (.B 67108351 .U (.W 67108865 [3] (.W 134217729 [3,5,7,13] (.B 191472811 .U (.W 268435457 [3,11] (.W 536870913 [3,5,29,233,307] (.W 1073741825 [3,11,8941] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,13,4549,9241] (.W 8589934593 [3,7] (.W 17179869185 [3,5,29,61,163] (.W 34359738369 [3,5,31] .L))))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,13,4549] (.W 8589934593 [3,7] (.W 17179869185 [3,29,61,163] .L))))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,13,4549,9241] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,61,163] .L)))) (.W 2147483649 [3,5] (.W 4294967297 [3,13,4549] (.W 8589934593 [3,5,7] (.W 17179869185 [3,61,163] .L))))))))))))) (by decide +kernel)
private theorem p487 : G l398 l396 134217729 := L (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,233,307] (.W 1073741825 [3,7,19,29] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,13,9241,33601] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,7,29,59,31189] (.W 34359738369 [3,5,7,31] (.W 68719476737 [3,5,7,11,17,283] .L)))))) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,13,33601] (.W 8589934593 [3,5,7] (.W 17179869185 [3,7,29,59,31189] .L))))) (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,13,19,9241,33601] (.W 8589934593 [3,5,7] (.B 16340961631 (.W 17179869185 [3,5,7,59,31189] (.W 34359738369 [3,5,13,31] .L)) (.W 17179869185 [3,5,7,59,31189] (.W 34359738369 [3,5,7,31] .L)))))) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,13,19,33601] (.W 8589934593 [3,5,7] (.B 16340961631 (.W 17179869185 [3,7,59,31189] .L) (.W 17179869185 [3,5,7,59,31189] .L))))))))) (.W 536870913 [3,5,233,307] (.W 1073741825 [3,7,19] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,13,9241,33601] (.W 8589934593 [3,5,7,761] .L))) (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,13,33601] (.W 8589934593 [3,5,7,761] .L)))) (.B 2147483647 (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,13,19,9241,33601] (.W 8589934593 [3,5,7,761] .L))) (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,13,19,33601] (.W 8589934593 [3,5,7,761] .L))))))))) (by decide +kernel)
private theorem p488 : G l400 l399 134217729 := L (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,29,233] (.W 1073741825 [3,7,19,29] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,41,9241,33601] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,7,29,59] (.W 34359738369 [3,5,7,31] .L))))) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,41,33601] (.W 8589934593 [3,5,7] (.W 17179869185 [3,7,29,59] .L))))) (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,19,41,9241,33601] (.W 8589934593 [3,5,7] (.B 16340961631 (.W 17179869185 [3,5,7,29,59] .L) (.W 17179869185 [3,5,7,29,59] .L))))) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,19,41,33601] (.W 8589934593 [3,5,7] (.B 16340961631 (.W 17179869185 [3,7,29,59] .L) (.W 17179869185 [3,5,7,29,59] .L))))))))) (.W 536870913 [3,5,29,233] (.W 1073741825 [3,7,19] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,41,9241,33601] (.W 8589934593 [3,5,7,761] .L))) (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,41,33601] (.W 8589934593 [3,5,7,761] .L)))) (.B 2147483647 (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,19,41,9241,33601] (.W 8589934593 [3,5,7,761] .L))) (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,19,41,33601] (.W 8589934593 [3,5,7,761] .L))))))))) (by decide +kernel)
private theorem p489 : G l402 l401 268435457 := L (.W 536870913 [3,5,29,31,47,103,233,307,967,5011] (.B 765891263 (.W 1073741825 [3,29] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.B 3063565051 (.W 4294967297 [3,5,9241] (.W 8589934593 [3,7,67] .L)) (.W 4294967297 [3,5,9241] (.W 8589934593 [3,7] .L)))) (.W 2147483649 [3,5] (.B 3063565051 (.W 4294967297 [3,5] .L) (.W 4294967297 [3,5] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.B 3063565051 (.W 4294967297 [3,5,9241] (.W 8589934593 [3,5,7,67] .L)) (.W 4294967297 [3,5,9241] .L))) (.W 2147483649 [3,5] (.B 3063565051 (.W 4294967297 [3,5] .L) (.W 4294967297 [3,5] .L)))))) (.W 1073741825 [3,7,11,13,19,29,37,47,677,51349] (.B 1610416127 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5] .L))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,19,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,19] .L)))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,11,23,157,14923] (.B 3936681887 (.W 4294967297 [3,5,9241,33601] .L) (.W 4294967297 [3,5,23,43,431,691,9241,33601] .L))) (.W 2147483649 [3,5,11,23,157,14923] (.B 3936681887 (.W 4294967297 [3,5,33601] .L) (.W 4294967297 [3,5,23,43,431,691,33601] .L)))) (.B 2147483647 (.W 2147483649 [3,5,11,23,157,349,14923] (.B 3936681887 (.W 4294967297 [3,5,19,9241,33601] .L) (.W 4294967297 [3,5,19,23,43,431,691,9241,33601] .L))) (.W 2147483649 [3,5,11,23,157,349,14923] (.B 3936681887 (.W 4294967297 [3,5,19,33601] .L) (.W 4294967297 [3,5,19,23,43,431,691,33601] .L))))))))) (by decide +kernel)
private theorem p490 : G l397 l403 268435457 := L (.W 536870913 [3,5,29,31,47,103,233,307,967,5011] (.B 765891263 (.W 1073741825 [3] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7] (.B 3063565051 (.W 4294967297 [3,5,9241] .L) (.W 4294967297 [3,5,9241] .L))) (.W 2147483649 [3,5,7] (.B 3063565051 (.W 4294967297 [3,5] .L) (.W 4294967297 [3,5] .L)))) (.B 2147483647 (.W 2147483649 [3,5,7] (.B 3063565051 (.W 4294967297 [3,9241] .L) (.W 4294967297 [3,9241] .L))) (.W 2147483649 [3,5,7] (.B 3063565051 (.W 4294967297 [3] .L) (.W 4294967297 [3] .L)))))) (.B 805300211 (.W 1073741825 [3,7,19] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,7,9241,33601] .L)) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,7,33601] .L))) (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,7,19,9241,33601] .L)) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,7,19,33601] .L))))) (.W 1073741825 [3,7,11,13,19,37,47,677,51349] (.B 1610416127 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,9241] .L)) (.W 2147483649 [3,5,7] (.W 4294967297 [3,5] .L))) (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,19,9241] .L)) (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,19] .L)))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7,11,23,71,157,14923] (.B 3936681887 (.W 4294967297 [3,5,9241,33601] .L) (.W 4294967297 [3,5,23,43,73,431,9241,33601] .L))) (.W 2147483649 [3,5,7,11,23,71,157,14923] (.B 3936681887 (.W 4294967297 [3,5,33601] .L) (.W 4294967297 [3,5,23,43,73,431,33601] .L)))) (.B 2147483647 (.W 2147483649 [3,5,7,11,23,71,157,349,14923] (.B 3936681887 (.W 4294967297 [3,5,19,9241,33601] .L) (.W 4294967297 [3,5,19,23,43,73,431,9241,33601] .L))) (.W 2147483649 [3,5,7,11,23,71,157,349,14923] (.B 3936681887 (.W 4294967297 [3,5,19,33601] .L) (.W 4294967297 [3,5,19,23,43,73,431,33601] .L)))))))))) (by decide +kernel)
private theorem p491 : G l397 l401 268435457 := B 536866807 (by decide) p489 p490
private theorem p492 : G l397 l401 134217729 := W [3,5,7,1223,4219] (by decide +kernel) p491
private theorem p493 : G l397 l399 134217729 := B 246042617 (by decide) p488 p492
private theorem p494 : G l397 l396 134217729 := B 230956007 (by decide) p487 p493
private theorem p495 : G l397 l396 67108865 := W [3,5,7,11,13,19,31,139,6761] (by decide +kernel) p494
private theorem p496 : G l397 l396 33554433 := W [3,11,13,47,53,61,1201,7669] (by decide +kernel) p495
private theorem p497 : G l394 l404 33554433 := L (.W 67108865 [3,11,13,47,53,61,97,1201,7669] (.W 134217729 [3,5,7,11,13,19,139,349,6761] (.B 230956007 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,233,307] (.W 1073741825 [3,7,19,8941] .L))) (.B 246042617 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,29,233] (.W 1073741825 [3,7,19,8941] .L))) (.W 268435457 [3,5,7,11,1223,4219] (.B 402650111 (.W 536870913 [3,5,29,233,307] (.W 1073741825 [3,7,19] .L)) (.W 536870913 [3,5,29,31,47,103,233,307,967,5011,14821] (.B 765891263 (.W 1073741825 [3,8941] .L) (.W 1073741825 [3,7,11,13,19,37,47,677,4297,8941,51349] .L))))))))) (by decide +kernel)
private theorem p498 : G l394 l396 33554433 := B 67108351 (by decide) p496 p497
private theorem p499 : G l394 l393 33554433 := B 47868203 (by decide) p486 p498
private theorem p500 : G l406 l405 33554433 := L (.B 67108351 (.W 67108865 [3] (.W 134217729 [3,5,7,13,31] (.B 191472811 (.W 268435457 [3,5] (.B 536866807 (.W 536870913 [3,5,17,29,233] (.W 1073741825 [3,23,29] (.B 1531782487 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,9241] (.W 8589934593 [3,7] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7] (.W 8589934593 [3,7] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,9241] (.W 8589934593 [3,5,7] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7] .L)))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,9241] (.W 8589934593 [3,7,73] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5] .L))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,9241] (.W 8589934593 [3,5,7,73] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5] .L))))))) (.W 536870913 [3,5,17,29,233] (.W 1073741825 [3,23] (.B 1531782487 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,7] .L))) (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,7,9241] .L)) (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,7] .L)))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,9241] .L)) (.W 2147483649 [3,5,7] (.W 4294967297 [3,5] .L))) (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,9241] .L)) (.W 2147483649 [3,5,7] (.W 4294967297 [3,5] .L))))))))) (.W 268435457 [3,5] (.B 536866807 (.W 536870913 [3,5,29,233] (.W 1073741825 [3,11,23,29] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L))))) (.W 536870913 [3,5,29,233] (.W 1073741825 [3,11,23] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7] .L) (.W 2147483649 [3,5,7] .L)) (.B 2147483647 (.W 2147483649 [3,5,7] .L) (.W 2147483649 [3,5,7] .L)))))))))) (.W 67108865 [3] (.W 134217729 [3,5,7,13] (.B 191472811 (.W 268435457 [3,5,11] (.W 536870913 [3,5,17,29,233] (.W 1073741825 [3,23,8941] .L))) (.W 268435457 [3,5,11] (.W 536870913 [3,5,29,233] (.W 1073741825 [3,11,23,8941] .L))))))) (by decide +kernel)
private theorem p501 : G l389 l407 33554433 := L (.B 67108351 (.W 67108865 [3,5,11,13,47,53,61,1201,7669] (.B 117014411 (.W 134217729 [3,5,7,13,31] (.W 268435457 [3,7] (.B 468057643 (.B 536866807 (.W 536870913 [3,5,29,233] (.W 1073741825 [3,5,19,29] .L)) (.W 536870913 [3,5,29,233] (.W 1073741825 [3,5,19] .L))) (.B 536866807 (.W 536870913 [3,5,29,233] (.W 1073741825 [3,19,29] .L)) (.W 536870913 [3,5,29,233] (.W 1073741825 [3,19] .L)))))) (.W 134217729 [3,5,7,11,13,19,31,139,6761] (.B 230956007 (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,233,251] (.W 1073741825 [3,7,19,23,29] .L)) (.W 536870913 [3,5,233,251] (.W 1073741825 [3,7,19,23] .L)))) (.W 268435457 [3,5,7,839,1223,4219] (.B 536866807 (.W 536870913 [3,5,17,19,29,31,47,103,233,251,967,5011] (.B 765891263 .L (.W 1073741825 [3,5,7,11,13,19,23,29,37,47,829,51349] .L))) (.W 536870913 [3,5,17,19,29,31,47,103,233,251,967,5011] (.B 765891263 .L (.B 805300211 .L (.W 1073741825 [3,5,7,11,13,19,23,37,47,829,51349] .L)))))))))) (.W 67108865 [3,5,11,13,47,53,61,97,1201,7669] (.B 117014411 (.W 134217729 [3,5,7,13] (.W 268435457 [3,7,11] (.B 468057643 (.W 536870913 [3,5,29,233] .L) (.W 536870913 [3,5,29,233] .L)))) (.W 134217729 [3,5,7,11,13,19,139,349,6761] (.B 230956007 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,233,251] .L)) (.W 268435457 [3,5,7,11,839,1223,4219] (.B 402650111 (.W 536870913 [3,5,29,233,251] .L) (.W 536870913 [3,5,17,19,29,31,47,103,233,251,967,5011,14821] .L)))))))) (by decide +kernel)
private theorem p502 : G l389 l405 33554433 := B 47868203 (by decide) p500 p501
private theorem p503 : G l389 l393 33554433 := B 41007103 (by decide) p499 p502
private theorem p504 : G l389 l393 16777217 := W [3,5,11,13,19,31,43,233,787,1259] (by decide +kernel) p503
private theorem p505 : G l389 l391 16777217 := B 30755327 (by decide) p485 p504
private theorem p506 : G l389 l388 16777217 := B 19502401 (by decide) p484 p505
private theorem p507 : G l389 l388 8388609 := W [3,5,7,11,31,71,1531] (by decide +kernel) p506
private theorem p508 : G l380 l408 8388609 := L (.W 16777217 [3,5,7,11,17,31,71,1531] (.B 19502401 (.W 33554433 [3,5,13,19,31,233,787] (.B 67108351 (.W 67108865 [3,7,11,53,1201,2671,7669] (.W 134217729 [3,5,7,13,19,31,6761] (.B 156019207 (.W 268435457 [3,5,7,13,59,1223] .L) (.W 268435457 [3,5,7,13,29,59,1223] .L)))) (.W 67108865 [3,7,11,53,97,1201,2671,7669] (.W 134217729 [3,5,7,13,19,6761] (.B 156019207 (.W 268435457 [3,5,7,11,13,59,1223] .L) (.W 268435457 [3,5,7,11,13,29,59,1223] .L)))))) (.B 30755327 (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,7,11,47] (.B 123021307 (.W 134217729 [3,7,11,13,31] (.W 268435457 [3,5,7,13,239] .L)) (.W 134217729 [3,7,11,13,31] (.W 268435457 [3,5,7,13] .L)))) (.W 67108865 [3,7,11,47] (.B 123021307 (.W 134217729 [3,7,11,13,349] (.W 268435457 [3,5,7,11,13,239] .L)) (.W 134217729 [3,7,11,13,349] (.W 268435457 [3,5,7,11,13] .L)))))) (.W 33554433 [3,5,11,13,19,31,43,233,787] (.B 41007103 (.B 47868203 (.B 67108351 (.W 67108865 [3,7] (.W 134217729 [3,5,7,13,31] (.B 191472811 (.W 268435457 [3,13] .L) (.W 268435457 [3,13] .L)))) (.W 67108865 [3,7] (.W 134217729 [3,5,7,13] .L))) (.B 67108351 (.W 67108865 [3,7,11,13,47,53,1201,2671,7669] (.W 134217729 [3,5,7,11,13,19,31,6761] (.B 246042617 (.W 268435457 [3,5,7,13] .L) (.W 268435457 [3,5,7,13,59,1223,4219,11287] .L)))) (.W 67108865 [3,7,11,13,47,53,97,1201,2671,7669] (.W 134217729 [3,5,7,11,13,19,349,6761] (.B 246042617 .L (.W 268435457 [3,5,7,11,13,59,1223,4219,11287] .L)))))) (.B 47868203 (.B 67108351 (.W 67108865 [3,7] (.W 134217729 [3,7,13,31] .L)) (.W 67108865 [3,7] (.W 134217729 [3,7,13] .L))) (.B 67108351 (.W 67108865 [3,5,7,11,13,47,53,1201,2671,7669] (.B 117014411 (.W 134217729 [3,7,13,31] .L) (.W 134217729 [3,5,7,11,13,19,31,6761] .L))) (.W 67108865 [3,5,7,11,13,47,53,97,1201,2671,7669] (.B 117014411 (.W 134217729 [3,7,13] .L) (.W 134217729 [3,5,7,11,13,19,349,6761] .L)))))))))) (by decide +kernel)
private theorem p509 : G l380 l388 8388609 := B 9623167 (by decide) p507 p508
private theorem p510 : G l380 l388 4194305 := W [3,5,7,13,23,47,1873] (by decide +kernel) p509
private theorem p511 : G l380 l386 4194305 := B 6291437 (by decide) p483 p510
private theorem p512 : G l380 l386 2097153 := W [3,5,7,11,13,61,67,113] (by decide +kernel) p511
private theorem p513 : G l380 l384 2097153 := B 4194271 (by decide) p482 p512
private theorem p514 : G l380 l382 2097153 := B 2562943 (by decide) p481 p513
private theorem p515 : G l380 l379 2097153 := B 2405791 (by decide) p480 p514
private theorem p516 : G l380 l379 1048577 := W [3,5,7,23,59,71,1109] (by decide +kernel) p515
private theorem p517 : G l380 l379 524289 := W [3,5,7,13] (by decide +kernel) p516
private theorem p518 : G l412 l409 2097153 := L .U (by decide +kernel)
private theorem p519 : G l415 l413 4194305 := L .U (by decide +kernel)
private theorem p520 : G l417 l416 8388609 := L .U (by decide +kernel)
private theorem p521 : G l420 l418 16777217 := L .U (by decide +kernel)
private theorem p522 : G l422 l421 33554433 := L .U (by decide +kernel)
private theorem p523 : G l424 l423 67108865 := L .U (by decide +kernel)
private theorem p524 : G l426 l425 536870913 := L .U (by decide +kernel)
private theorem p525 : G l428 l427 1073741825 := L .U (by decide +kernel)
private theorem p526 : G l430 l429 1073741825 := L (.B 2147483647 .U (.W 2147483649 [3,5,17,31] (.B 4085219953 .U (.W 4294967297 [3,5,113,151] (.B 6441664507 .U (.W 8589934593 [3,5,7,19,43,419] (.W 17179869185 [3,5,7,17,59] (.B 19708239871 .U (.W 34359738369 [3,5,7,31,37,33773] (.B 37491846943 .U (.W 68719476737 [3,5,7,89,1171] (.B 137437872127 .U (.W 137438953473 [3,5,17,79,223,887] (.B 261455619871 .U (.B 261456134143 .U (.W 274877906945 [3,5,88093] (.W 549755813889 [3,5,7,13,17,19,17093] (.W 1099511627777 [3,5,19,61,97,7207] (.W 2199023255553 [3,5,7,11,13,13367,101627] (.W 4398046511105 [3,5,17,379,23911] (.W 8796093022209 [3,5,47,151,191,431,20333] (.B 9597912817663 (.W 17592186044417 [3] .L) (.B 16733159671807 (.W 17592186044417 [3,5] .L) (.W 17592186044417 [3,5,13,29,281] .L)))))))))))))))))))))))) (by decide +kernel)
private theorem p527 : G l432 l431 1073741825 := L (.B 2147483647 .U (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,113,151,33601] (.W 8589934593 [3,5,7,19,419] (.W 17179869185 [3,5,7,17,59] (.B 19708239871 .U (.W 34359738369 [3,5,7,31,139,33773] (.B 37491846943 .U (.B 39411668161 .U (.W 68719476737 [3,5,11,89,1171] (.W 137438953473 [3,5,17,223,887,1531] (.B 261455619871 .U (.B 261456134143 .U (.W 274877906945 [3,5,23,31,47,88093] (.B 522848436223 .U (.W 549755813889 [3,5,7,13,17] (.W 1099511627777 [3,5,7,11,19,61,97,7207] (.W 2199023255553 [3,5,13,83,13367,101627] (.W 4398046511105 [3,5,11,17,29,379,503,1933,23911] (.W 8796093022209 [3,5,19,47,151,431,13177] (.B 9597912817663 (.W 17592186044417 [3,5,43,587] .L) (.B 16733159671807 (.W 17592186044417 [3,5,281,587] .L) (.W 17592186044417 [3,5,29,43,281,587] .L))))))))))))))))))))))) (by decide +kernel)
private theorem p528 : G l435 l433 2147483649 := L .U (by decide +kernel)
private theorem p529 : G l437 l436 2147483649 := L .U (by decide +kernel)
private theorem p530 : G l439 l438 4294967297 := L (.W 8589934593 [3,5,7,19,43] (.W 17179869185 [3,5,7,17,59] (.W 34359738369 [3,5,7,31,33773,269383] (.W 68719476737 [3,5,7,11,17,89,1171] (.B 137437872127 (.W 137438953473 [3,5,223,887] (.B 261455619871 (.W 274877906945 [3,5,11,23,47] (.B 472997756863 (.W 549755813889 [3,5,7,11] (.W 1099511627777 [3,5,7] (.W 2199023255553 [3,13,1753,13367] .L))) (.W 549755813889 [3,5,7,11] (.W 1099511627777 [3,5,7] (.W 2199023255553 [3,5,13,1753,13367] .L))))) (.B 261456134143 (.W 274877906945 [3,5,11,23,47] (.B 472997756863 (.W 549755813889 [3,5,7,17] (.W 1099511627777 [3,5,7,61] (.W 2199023255553 [3,5,7,13,13367] (.W 4398046511105 [3,5,11,31,503,3557] .L)))) (.W 549755813889 [3,5,7,17] (.W 1099511627777 [3,5,7,61] (.W 2199023255553 [3,5,7,13,13367] .L))))) (.W 274877906945 [3,5,11,23,47,88093] (.B 472997756863 (.B 522848436223 (.W 549755813889 [3,5,7,17] (.W 1099511627777 [3,5,7] (.W 2199023255553 [3,5,13,13367] .L))) (.W 549755813889 [3,5,7,17] (.W 1099511627777 [3,5,7,61,97,7207] (.W 2199023255553 [3,5,7,13,13367] .L)))) (.B 522848436223 (.W 549755813889 [3,5,7,17] (.W 1099511627777 [3,5,7] (.W 2199023255553 [3,5,13,13367] .L))) (.W 549755813889 [3,5,7,17] (.W 1099511627777 [3,5,7,61,97,7207] (.W 2199023255553 [3,5,7,13,13367] .L))))))))) (.W 137438953473 [3,5,223,887] (.B 261455619871 (.W 274877906945 [3,5,23,47,347] (.B 472997756863 (.W 549755813889 [3,5,7,11,19] (.W 1099511627777 [3,5,7,43] .L)) (.W 549755813889 [3,5,7,11,19] (.W 1099511627777 [3,5,7,43] .L)))) (.B 261456134143 (.W 274877906945 [3,5,23,47,347] (.B 472997756863 (.W 549755813889 [3,5,7,17,19] (.W 1099511627777 [3,5,7,43,61] (.W 2199023255553 [3,5,7,13,13367] .L))) (.W 549755813889 [3,5,7,17,19] (.W 1099511627777 [3,5,7,43,61] .L)))) (.W 274877906945 [3,5,23,47,347,88093] (.B 472997756863 (.B 522848436223 (.W 549755813889 [3,5,7,17,19] (.W 1099511627777 [3,5,7] .L)) (.W 549755813889 [3,5,7,17,19] (.W 1099511627777 [3,5,7,43,61,97,7207] .L))) (.B 522848436223 (.W 549755813889 [3,5,7,17,19] (.W 1099511627777 [3,5,7] .L)) (.W 549755813889 [3,5,7,17,19] (.W 1099511627777 [3,5,7,43,61,97,7207] .L))))))))))))) (by decide +kernel)
private theorem p531 : G l441 l440 8589934593 := L (.W 17179869185 [3,5] (.B 19708239871 (.W 34359738369 [3,5,7,31,33773] (.W 68719476737 [3,7,17,4937] (.B 137437872127 (.W 137438953473 [3,5,223,887] (.W 274877906945 [3,5,11,59,619] (.W 549755813889 [3,5,7,17] (.B 630663675871 (.W 1099511627777 [3,5,7,113] .L) (.W 1099511627777 [3,5,7,113] .L))))) (.W 137438953473 [3,5,223,887] (.W 274877906945 [3,5,59,619] (.W 549755813889 [3,5,7,17,19] (.B 630663675871 (.W 1099511627777 [3,7,113] .L) (.W 1099511627777 [3,7,113] .L)))))))) (.W 34359738369 [3,5,7,31,33773] (.W 68719476737 [3,7,17] (.B 137437872127 (.W 137438953473 [3,5,17,223,887] (.W 274877906945 [3,5,11,59] .L)) (.W 137438953473 [3,5,17,223,887] (.W 274877906945 [3,5,59] .L))))))) (by decide +kernel)
private theorem p532 : G l443 l442 8589934593 := L (.W 17179869185 [3,5,7] (.B 19708239871 (.W 34359738369 [3,7,31,33773] (.W 68719476737 [3,7,11,17,31,4937] (.B 137437872127 (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,11,23,619] (.W 549755813889 [3,7,17] .L))) (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,23,347,619] (.W 549755813889 [3,7,17,19] .L)))))) (.W 34359738369 [3,7,31,33773] (.B 39411668161 (.W 68719476737 [3,17,31] (.B 78823336321 (.B 137437872127 (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,11,71] (.W 549755813889 [3,7,17] .L))) (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,71] .L))) (.B 137437872127 (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,11] .L)) (.W 137438953473 [3,5,223] (.W 274877906945 [3,5] .L))))) (.W 68719476737 [3,7,11,17,31] (.B 137437872127 (.W 137438953473 [3,5,17,223] (.W 274877906945 [3,5,11,23,31] .L)) (.W 137438953473 [3,5,17,223] (.W 274877906945 [3,5,23,31,347] .L)))))))) (by decide +kernel)
private theorem p533 : G l445 l444 8589934593 := L (.W 17179869185 [3,5,7,59] (.B 19708239871 (.W 34359738369 [3,7,31,33773] (.W 68719476737 [3,5,7,11,17,167,1171,4937] (.B 137437872127 (.W 137438953473 [3,5,223] (.B 261455619871 (.W 274877906945 [3,5,11,23,619] (.W 549755813889 [3,7,11] .L)) (.B 261456134143 (.W 274877906945 [3,5,11,23,619] (.W 549755813889 [3,5,7,17] (.B 630663675871 (.W 1099511627777 [3,5,7,61,347] .L) (.W 1099511627777 [3,5,7,61,347] .L)))) (.W 274877906945 [3,5,11,23,619] (.B 522848436223 (.W 549755813889 [3,7,17] .L) (.W 549755813889 [3,7,17] .L)))))) (.W 137438953473 [3,5,223] (.B 261455619871 (.W 274877906945 [3,5,23,347,619] (.W 549755813889 [3,7,11,19] .L)) (.B 261456134143 (.W 274877906945 [3,5,23,347,619] (.W 549755813889 [3,5,7,17,19] .L)) (.W 274877906945 [3,5,23,347,619] (.B 522848436223 (.W 549755813889 [3,7,17,19] .L) (.W 549755813889 [3,7,17,19] .L))))))))) (.W 34359738369 [3,7,31,33773] (.B 37491846943 (.W 68719476737 [3,7,11,17,167] (.B 137437872127 (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,11,23] .L)) (.W 137438953473 [3,5,223] (.W 274877906945 [3,5,23,347] .L)))) (.B 39411668161 (.W 68719476737 [3,5,7,17,167,1171] (.B 78823336321 (.B 137437872127 (.W 137438953473 [3,5,223] (.B 261455619871 (.W 274877906945 [3,5,11,71] (.W 549755813889 [3,7,11] .L)) (.B 261456134143 (.W 274877906945 [3,5,11,71] (.W 549755813889 [3,5,7,17] .L)) (.W 274877906945 [3,5,11,71] (.W 549755813889 [3,7,17] .L))))) (.W 137438953473 [3,5,223] (.B 261455619871 (.W 274877906945 [3,5,71] .L) (.B 261456134143 (.W 274877906945 [3,5,71] (.W 549755813889 [3,5,7,17,19] .L)) (.W 274877906945 [3,5,71] (.W 549755813889 [3,7,17,19] .L)))))) (.B 137437872127 (.W 137438953473 [3,5,223] (.B 261455619871 (.W 274877906945 [3,5,11] .L) (.B 261456134143 (.W 274877906945 [3,5,11] (.B 315293345287 (.W 549755813889 [3,5,7,17] .L) (.W 549755813889 [3,5,7,17] .L))) (.W 274877906945 [3,5,11] .L)))) (.W 137438953473 [3,5,223] (.B 261455619871 (.W 274877906945 [3,5] .L) (.B 261456134143 (.W 274877906945 [3,5] .L) (.W 274877906945 [3,5] .L))))))) (.W 68719476737 [3,5,7,11,17,167,1171] (.B 137437872127 (.W 137438953473 [3,5,17,223] (.B 261455619871 (.W 274877906945 [3,5,11,23,31] .L) (.B 261456134143 (.W 274877906945 [3,5,11,23,31] .L) (.W 274877906945 [3,5,11,23,31] .L)))) (.W 137438953473 [3,5,17,223] (.B 261455619871 (.W 274877906945 [3,5,23,31,347] .L) (.B 261456134143 (.W 274877906945 [3,5,23,31,347] .L) (.W 274877906945 [3,5,23,31,347] .L))))))))))) (by decide +kernel)
private theorem p534 : G l447 l446 17179869185 := L (.B 29955677783 (.W 34359738369 [3,7,31,33773] (.W 68719476737 [3,7,11,17,4937] (.B 137437872127 (.W 137438953473 [3,5,59,223] (.W 274877906945 [3,5,11,23,619] .L)) (.W 137438953473 [3,5,59,223] (.W 274877906945 [3,5,23,347,619] .L))))) (.W 34359738369 [3,5,7,11,13,31,4241,17839,33773] (.B 51539607551 (.W 68719476737 [3,5,7,11,17,89,1171,4937] (.B 137437872127 (.W 137438953473 [3,5,223,887] (.B 261455619871 (.W 274877906945 [3,5,11,23,47,619] .L) (.B 261456134143 (.W 274877906945 [3,5,11,23,47,619] .L) (.W 274877906945 [3,5,11,23,47,619,88093] .L)))) (.W 137438953473 [3,5,223,887] (.B 261455619871 (.W 274877906945 [3,5,11,23,47,347,619] .L) (.B 261456134143 (.W 274877906945 [3,5,11,23,47,347,619] .L) (.W 274877906945 [3,5,11,23,47,347,619,88093] .L)))))) (.W 68719476737 [3,5,7,11,17,29,89,1171,1571,1667,4937,11437,73061] (.B 137437872127 (.W 137438953473 [3,5,7,19,29,43,53,223,569,887] (.B 206158430111 (.B 261455619871 (.W 274877906945 [3,11,23,47,619] .L) (.B 261456134143 (.W 274877906945 [3,5,11,23,47,619] .L) (.W 274877906945 [3,5,11,23,47,619,88093] .L))) (.B 261455619871 (.W 274877906945 [3,5,7,11,23,47,619,15731761] .L) (.B 261456134143 (.W 274877906945 [3,5,7,11,23,47,53,619,15731761] .L) (.W 274877906945 [3,5,7,11,13,23,47,53,619,10529,88093,15731761] .L))))) (.W 137438953473 [3,5,7,19,29,43,53,223,569,887] (.B 206158430111 (.B 261455619871 (.W 274877906945 [3,23,47,347,619] .L) (.B 261456134143 (.W 274877906945 [3,5,23,47,347,619] .L) (.W 274877906945 [3,5,23,47,347,619,88093] .L))) (.B 261455619871 (.W 274877906945 [3,5,7,11,23,47,347,619,1151,15731761] .L) (.B 261456134143 (.W 274877906945 [3,5,7,11,23,47,53,347,619,1151,15731761] .L) (.W 274877906945 [3,5,7,11,13,23,47,53,163,347,619,1151,10529,88093,15731761] .L)))))))))) (by decide +kernel)
private theorem p535 : G l449 l448 17179869185 := L (.W 34359738369 [3,7,31,33773] (.B 39411668161 (.W 68719476737 [3,17] (.B 78823336321 (.B 137437872127 (.W 137438953473 [3,5,59,223] (.W 274877906945 [3,5,11,71] .L)) (.W 137438953473 [3,5,59,223] (.W 274877906945 [3,5,71] .L))) (.B 137437872127 (.W 137438953473 [3,5,59,223] (.W 274877906945 [3,5,11] .L)) (.W 137438953473 [3,5,59,223] (.W 274877906945 [3,5] .L))))) (.W 68719476737 [3,7,11,17] (.B 137437872127 (.W 137438953473 [3,5,17,59,223] (.W 274877906945 [3,5,11,23,31] .L)) (.W 137438953473 [3,5,17,59,223] .L))))) (by decide +kernel)
private theorem p536 : G l451 l450 34359738369 := L (.B 51539607551 (.W 68719476737 [3,5,7,11,17] (.B 137437872127 (.W 137438953473 [3,5,223,887] (.W 274877906945 [3,5,11,23,47] .L)) (.W 137438953473 [3,5,223,887] (.W 274877906945 [3,5,11,23,47,347] .L)))) (.W 68719476737 [3,5,7,11,17,1667,11437,73061] (.B 137437872127 (.W 137438953473 [3,5,7,19,43,53,223,887] (.B 206158430111 .L (.W 274877906945 [3,5,7,11,23,47,53,30809,15731761] .L))) (.W 137438953473 [3,5,7,19,43,53,223,887] (.B 206158430111 .L (.W 274877906945 [3,5,7,23,47,53,347,1151,30809,15731761] .L)))))) (by decide +kernel)
private theorem p537 : G l453 l452 34359738369 := L (.B 51539607551 (.W 68719476737 [3,5,7,17,89,1171] (.B 78823336321 (.B 137437872127 (.W 137438953473 [3,5,223,887] (.B 261455619871 (.W 274877906945 [3,5,11,71] .L) (.B 261456134143 (.W 274877906945 [3,5,11,71] .L) (.W 274877906945 [3,5,11,71,88093] .L)))) (.W 137438953473 [3,5,223,887] (.B 261455619871 (.W 274877906945 [3,5,11,71] .L) (.B 261456134143 (.W 274877906945 [3,5,11,71] .L) (.W 274877906945 [3,5,11,71,88093] .L))))) (.B 137437872127 (.W 137438953473 [3,5,223,887] (.B 261455619871 (.W 274877906945 [3,5,11] .L) (.B 261456134143 (.W 274877906945 [3,5,11] .L) (.W 274877906945 [3,5,11,88093] .L)))) (.W 137438953473 [3,5,223,887] (.B 261455619871 (.W 274877906945 [3,5,11] .L) (.B 261456134143 (.W 274877906945 [3,5,11] .L) (.W 274877906945 [3,5,11,88093] .L))))))) (.W 68719476737 [3,5,7,17,29,89,1171,1571,1667,11437,73061] (.B 78823336321 (.B 137437872127 (.W 137438953473 [3,5,7,19,53,223,569,887] (.B 206158430111 (.B 261455619871 .L (.B 261456134143 (.W 274877906945 [3,11,71] .L) (.W 274877906945 [3,11,71,88093] .L))) (.B 261455619871 (.W 274877906945 [3,5,7,11,23,71] .L) (.B 261456134143 (.W 274877906945 [3,5,7,11,23,53,71] .L) (.W 274877906945 [3,5,7,11,13,23,53,71,619,88093] .L))))) (.W 137438953473 [3,5,7,19,53,223,569,887] (.B 206158430111 (.B 261455619871 .L (.B 261456134143 (.W 274877906945 [3,71] .L) (.W 274877906945 [3,5,71,88093] .L))) (.B 261455619871 (.W 274877906945 [3,5,7,23,71,1151] .L) (.B 261456134143 (.W 274877906945 [3,5,7,23,53,71,1151] .L) (.W 274877906945 [3,5,7,13,23,53,71,163,619,1151,88093] .L)))))) (.B 137437872127 (.W 137438953473 [3,5,7,19,53,223,569,887] (.B 206158430111 .L (.B 261455619871 .L (.B 261456134143 (.W 274877906945 [3,5,7,11,23,53] .L) (.W 274877906945 [3,5,7,11,13,23,53,619,88093] .L))))) (.W 137438953473 [3,5,7,19,53,223,569,887] .L))))) (by decide +kernel)
private theorem p538 : G l434 l454 34359738369 := L (.B 51539607551 (.W 68719476737 [3,5,7,11,17,89,1171] (.B 137437872127 (.W 137438953473 [3,5,17,223,887] (.B 261455619871 (.W 274877906945 [3,5,11,23,31,47] .L) (.B 261456134143 (.W 274877906945 [3,5,11,23,31,47] .L) (.W 274877906945 [3,5,11,23,31,47,88093] .L)))) (.W 137438953473 [3,5,17,223,887] (.B 261455619871 .L (.B 261456134143 (.W 274877906945 [3,5,11,23,31,47,347] .L) (.W 274877906945 [3,5,11,23,31,47,347,88093] .L)))))) (.W 68719476737 [3,5,7,11,17,29,89,1171,1571,1667,11437,73061] (.B 112475540831 (.B 137437872127 (.W 137438953473 [3,5,223,887] .L) (.W 137438953473 [3,5,223,887] .L)) (.B 137437872127 (.W 137438953473 [3,5,7,17,19,29,43,53,223,569,887] .L) (.W 137438953473 [3,5,7,17,19,29,43,53,223,569,887] .L))))) (by decide +kernel)
private theorem p539 : G l434 l452 34359738369 := B 39411668161 (by decide) p537 p538
private theorem p540 : G l434 l450 34359738369 := B 37491846943 (by decide) p536 p539
private theorem p541 : G l434 l450 17179869185 := W [3,5,7,11,13,31,3083,4241,17839,33773] (by decide +kernel) p540
private theorem p542 : G l434 l448 17179869185 := B 29955677783 (by decide) p535 p541
private theorem p543 : G l434 l446 17179869185 := B 19708239871 (by decide) p534 p542
private theorem p544 : G l434 l446 8589934593 := W [3,5,7,11,17,23,59,109,467,1237,12893] (by decide +kernel) p543
private theorem p545 : G l434 l444 8589934593 := B 15746721791 (by decide) p533 p544
private theorem p546 : G l434 l442 8589934593 := B 14977838891 (by decide) p532 p545
private theorem p547 : G l434 l440 8589934593 := B 12254260223 (by decide) p531 p546
private theorem p548 : G l434 l440 4294967297 := W [3,5,7,19,43,59,79,101,127,419,30431] (by decide +kernel) p547
private theorem p549 : G l434 l438 4294967297 := B 7390589951 (by decide) p530 p548
private theorem p550 : G l434 l438 2147483649 := W [3,5,7,43,113,151,431,9241,33601] (by decide +kernel) p549
private theorem p551 : G l434 l436 2147483649 := B 4085219953 (by decide) p529 p550
private theorem p552 : G l434 l433 2147483649 := B 3221200127 (by decide) p528 p551
private theorem p553 : G l434 l433 1073741825 := W [3,5,7,11,17,31,14923] (by decide +kernel) p552
private theorem p554 : G l456 l455 2147483649 := L (.W 4294967297 [3,5,113,151,33601] (.W 8589934593 [3,5,7,19,419] (.W 17179869185 [3,5,7,17,41,59] (.B 19708239871 (.W 34359738369 [3,5,7,31,33773] (.W 68719476737 [3,5,11,89,211,1171,4937] .L)) (.W 34359738369 [3,5,7,31,33773] (.B 37491846943 (.W 68719476737 [3,5,11,211] .L) (.B 39411668161 (.W 68719476737 [3,5,89,211,1171] .L) (.W 68719476737 [3,5,11,89,211,1171] .L)))))))) (by decide +kernel)
private theorem p555 : G l419 l457 2147483649 := L (.B 4085219953 (.W 4294967297 [3,5,7,431,33601] (.B 7390589951 (.W 8589934593 [3,5,7,19] (.W 17179869185 [3,7] (.B 32681759623 (.W 34359738369 [3,5,31,33773,269383] (.W 68719476737 [3,5,11] .L)) (.W 34359738369 [3,5,31,33773,269383] (.W 68719476737 [3,5,11] .L))))) (.W 8589934593 [3,5,7,19,59,101,419,30431] (.B 15746721791 (.W 17179869185 [3,7] (.B 19708239871 (.B 32681759623 (.W 34359738369 [3,31,33773] (.W 68719476737 [3,5,11,167,4937] .L)) (.W 34359738369 [3,31,33773] (.W 68719476737 [3,11,167,4937] .L))) (.B 32681759623 (.W 34359738369 [3,31,33773] (.B 39411668161 (.W 68719476737 [3,5,167] .L) (.W 68719476737 [3,5,11,167] .L))) (.W 34359738369 [3,31,33773] (.B 39411668161 (.W 68719476737 [3,167] .L) (.W 68719476737 [3,11,167] .L)))))) (.W 17179869185 [3,7,11,1237] (.B 19708239871 (.B 32681759623 (.W 34359738369 [3,5,7,13,31,33773] (.B 51539607551 (.W 68719476737 [3,5,11,4937] .L) (.W 68719476737 [3,5,11,4937,11437] .L))) (.W 34359738369 [3,5,7,13,31,173,33773] (.B 51539607551 (.W 68719476737 [3,5,11,4937] .L) (.W 68719476737 [3,5,11,4937,11437] .L)))) (.B 32681759623 (.W 34359738369 [3,5,7,13,31,3083,33773] (.B 39411668161 (.B 51539607551 (.W 68719476737 [3,5] .L) (.W 68719476737 [3,5,11437] .L)) (.B 51539607551 (.W 68719476737 [3,5,11] .L) (.W 68719476737 [3,5,11,11437] .L)))) (.W 34359738369 [3,5,7,13,31,173,3083,33773] (.B 39411668161 (.B 51539607551 (.W 68719476737 [3] .L) (.W 68719476737 [3,5,11437] .L)) (.B 51539607551 (.W 68719476737 [3,5,11] .L) (.W 68719476737 [3,5,11,11437] .L))))))))))) (.W 4294967297 [3,5,7,43,113,151,431,33601] (.B 7390589951 (.W 8589934593 [3,5,7,19,43] (.W 17179869185 [3,5,7,17,59] (.W 34359738369 [3,5,7,31,33773,269383] .L))) (.W 8589934593 [3,5,7,19,43,59,79,101,127,419,30431] (.B 12254260223 (.W 17179869185 [3] (.B 19708239871 (.W 34359738369 [3,5,7,31,33773] .L) (.W 34359738369 [3,5,7,31,33773] .L))) (.B 14977838891 (.W 17179869185 [3,7] (.B 19708239871 (.W 34359738369 [3,7,31,33773] .L) (.W 34359738369 [3,7,31,33773] .L))) (.B 15746721791 (.W 17179869185 [3,5,7,59] (.B 19708239871 (.W 34359738369 [3,7,31,33773] .L) (.W 34359738369 [3,7,31,33773] .L))) (.W 17179869185 [3,5,7,11,17,23,59,467,1237,12893] (.B 19708239871 (.B 29955677783 (.W 34359738369 [3,7,31,33773] .L) (.W 34359738369 [3,5,7,11,13,31,4241,17839,33773] .L)) (.B 29955677783 (.W 34359738369 [3,7,31,33773] .L) (.W 34359738369 [3,5,7,11,13,31,3083,4241,17839,33773] .L))))))))))) (by decide +kernel)
private theorem p556 : G l419 l455 2147483649 := B 3221200127 (by decide) p554 p555
private theorem p557 : G l419 l455 1073741825 := W [3,5,7,11,17,31,14923] (by decide +kernel) p556
private theorem p558 : G l419 l433 1073741825 := B 2147483647 (by decide) p553 p557
private theorem p559 : G l419 l431 1073741825 := B 1610600063 (by decide) p527 p558
private theorem p560 : G l419 l429 1073741825 := B 1610416127 (by decide) p526 p559
private theorem p561 : G l419 l427 1073741825 := B 1231764991 (by decide) p525 p560
private theorem p562 : G l419 l427 536870913 := W [3,11,19,37,43,113,137,3037,51349] (by decide +kernel) p561
private theorem p563 : G l419 l425 536870913 := B 765891263 (by decide) p524 p562
private theorem p564 : G l419 l425 268435457 := W [3,5,7,13,17,31,47,71,103,233,2551,5011] (by decide +kernel) p563
private theorem p565 : G l419 l425 134217729 := W [3,5,7,13,1223,3221,4219] (by decide +kernel) p564
private theorem p566 : G l419 l425 67108865 := W [3,5,7,11,13,19,37,41,229,6761] (by decide +kernel) p565
private theorem p567 : G l419 l423 67108865 := B 100663097 (by decide) p523 p566
private theorem p568 : G l419 l423 33554433 := W [3,7,11,13,47,1201,2707,7669] (by decide +kernel) p567
private theorem p569 : G l419 l421 33554433 := B 47868203 (by decide) p522 p568
private theorem p570 : G l419 l421 16777217 := W [3,5,7,11,19,31,37,43,787,2357] (by decide +kernel) p569
private theorem p571 : G l419 l418 16777217 := B 33554167 (by decide) p521 p570
private theorem p572 : G l419 l418 8388609 := W [3,5,11,31,1531] (by decide +kernel) p571
private theorem p573 : G l460 l458 33554433 := L (.W 67108865 [3,5,17] (.W 134217729 [3,5,7,13] (.B 191472811 (.W 268435457 [3,5,7] (.W 536870913 [3,13,17,233] (.B 1073733343 (.W 1073741825 [3,5] (.B 1231764991 (.B 1531782487 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,7,11,59,9241] (.W 8589934593 [3,7,17,19] (.W 17179869185 [3,5,83857] .L)))) (.W 2147483649 [3,5] (.W 4294967297 [3,7,11,59] (.W 8589934593 [3,7,17,19] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,11,59,9241] (.W 8589934593 [3,7,17,19,73] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,11,59] (.W 8589934593 [3,7,17,19,73] .L))))) (.B 1531782487 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,7,59,9241] (.W 8589934593 [3,7,17,19,419] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,7,59] (.W 8589934593 [3,7,17,19,419] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,59,9241] (.W 8589934593 [3,7,17,19,73,419] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,59] .L)))))) (.W 1073741825 [3,5] (.B 1231764991 (.B 1531782487 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,11,59,9241] (.W 8589934593 [3,7,19] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,11,59] (.W 8589934593 [3,7,19] .L)))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,59,9241] (.W 8589934593 [3,7,19,73] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,59] .L)))) (.B 1531782487 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,59,9241] (.W 8589934593 [3,7,19,419] .L))) (.W 2147483649 [3,5] (.W 4294967297 [3,5,7,59] .L))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,59,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,59] .L))))))))) (.W 268435457 [3,5,7] (.W 536870913 [3,13,17,233] (.B 1073733343 (.W 1073741825 [3,5,11] (.B 1231764991 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,11,59,4549,9241] .L)) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)))) (.W 1073741825 [3,5,11] (.B 1231764991 (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)))))))))) (by decide +kernel)
private theorem p574 : G l459 l461 33554433 := L (.W 67108865 [3,5,7,11,13,17,19,47,1201,7669] (.W 134217729 [3,5,7,11,13,17,37,6761] (.B 201325001 (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,13,17,233] (.B 805300003 (.W 1073741825 [3,5,19] .L) (.W 1073741825 [3,5,19] .L)))) (.W 268435457 [3,5,7,29,1223,3221,4219] (.W 536870913 [3,5,7,13,17,31,47,71,103,233,5011] (.B 765891263 .L (.B 805300007 (.W 1073741825 [3,5,19] .L) (.B 805304831 (.B 1073733343 (.W 1073741825 [3,19] .L) (.W 1073741825 [3,19] .L)) (.B 1073733343 (.W 1073741825 [3,5,11,19,37,43,137,51349] .L) (.W 1073741825 [3,5,11,19,37,43,137,51349] .L)))))))))) (by decide +kernel)
private theorem p575 : G l459 l458 33554433 := B 47868203 (by decide) p573 p574
private theorem p576 : G l459 l458 16777217 := W [3,5,7,11,19,31,37,43,787,2357] (by decide +kernel) p575
private theorem p577 : G l414 l462 16777217 := L (.W 33554433 [3,5,7,11,19,31,37,43,787,2357] (.B 47868203 (.W 67108865 [3,5] (.W 134217729 [3,5,7,13,229] (.B 191472811 (.W 268435457 [3,7] (.W 536870913 [3,7,13,17,233] .L)) (.W 268435457 [3,7] (.W 536870913 [3,7,13,17,233] .L))))) (.W 67108865 [3,5,7,11,13,19,47,1201,2707,7669] (.W 134217729 [3,5,7,11,13,17,37,41,229,6761] (.W 268435457 [3,5,7,13,29,1223,3221,4219] (.W 536870913 [3,5,7,13,17,31,47,71,103,233,5011] .L)))))) (by decide +kernel)
private theorem p578 : G l414 l458 16777217 := B 33554167 (by decide) p576 p577
private theorem p579 : G l414 l458 8388609 := W [3,5,11,31,47,1531] (by decide +kernel) p578
private theorem p580 : G l414 l418 8388609 := B 16777183 (by decide) p572 p579
private theorem p581 : G l414 l416 8388609 := B 15377657 (by decide) p520 p580
private theorem p582 : G l414 l416 4194305 := W [3,5,7,13,23,47] (by decide +kernel) p581
private theorem p583 : G l414 l413 4194305 := B 4811581 (by decide) p519 p582
private theorem p584 : G l414 l413 2097153 := W [3,5,7,13,61,113] (by decide +kernel) p583
private theorem p585 : G l465 l463 8388609 := L .U (by decide +kernel)
private theorem p586 : G l467 l466 8388609 := L (.B 16777183 .U (.W 16777217 [3,5,71,1531] (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,11,47,59,61] (.W 134217729 [3,7,11,31] (.B 153970591 (.W 268435457 [3,5,7,11] (.B 536866807 (.W 536870913 [3,5,7,23,233] (.W 1073741825 [3,5,7,19,29] (.B 1231764727 (.B 2147483647 (.W 2147483649 [3,19,14923] (.W 4294967297 [3,5,7,17,59,9241,33601] (.B 8170488607 (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,11,53,59] .L)) (.W 8589934593 [3,5,7,1447] (.W 17179869185 [3,5,7,53,59] .L))))) (.W 2147483649 [3,19,14923] (.W 4294967297 [3,5,7,17,59,33601] (.B 8170488607 (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,11,53,59] .L)) (.W 8589934593 [3,5,7,1447] (.W 17179869185 [3,5,7,53,59] .L)))))) (.B 2147483647 (.W 2147483649 [3,19,14923] (.W 4294967297 [3,5,17,59,9241,33601] (.B 8170488607 (.W 8589934593 [3,7,18517] .L) (.W 8589934593 [3,5,7,1447,18517] (.W 17179869185 [3,5,7,53,59] .L))))) (.W 2147483649 [3,19,14923] (.W 4294967297 [3,5,17,59,33601] (.B 8170488607 (.W 8589934593 [3,7,18517] .L) (.W 8589934593 [3,5,7,1447,18517] .L)))))))) (.W 536870913 [3,5,7,23,233] (.W 1073741825 [3,5,7,19] (.B 1231764727 (.B 2147483647 (.W 2147483649 [3,7,19,14923] (.W 4294967297 [3,5,7,17,59,9241,33601] (.B 8170488607 (.W 8589934593 [3,7,761] .L) (.W 8589934593 [3,5,7,761,1447] .L)))) (.W 2147483649 [3,7,19,14923] (.W 4294967297 [3,5,7,17,59,33601] (.B 8170488607 .L (.W 8589934593 [3,5,7,761,1447] .L))))) (.B 2147483647 (.W 2147483649 [3,7,19,14923] (.W 4294967297 [3,5,17,59,9241,33601] (.B 8170488607 .L (.W 8589934593 [3,5,7,761,1447,18517] .L)))) (.W 2147483649 [3,7,19,14923] (.W 4294967297 [3,5,17,59,33601] .L)))))))) (.W 268435457 [3,5,7,11] (.B 536866807 (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19,29] (.B 2147483647 (.W 2147483649 [3,19,14923] .L) (.W 2147483649 [3,19,14923] .L)))) (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19,29] (.B 2147483647 (.W 2147483649 [3,7,19,14923] .L) (.W 2147483649 [3,7,19,14923] .L))))))))) (.W 67108865 [3,5,11,47,59,61] (.W 134217729 [3,7,11,349] (.B 153970591 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,23,233] (.W 1073741825 [3,5,7,19,8941] .L))) (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19,29,8941] .L)))))))))) (by decide +kernel)
private theorem p587 : G l470 l468 33554433 := L (.B 67108351 .U (.W 67108865 [3,61] (.W 134217729 [3,5,7,19] (.B 153970591 (.B 191472811 .U (.W 268435457 [3,11] (.W 536870913 [3,5,13,23,233] (.W 1073741825 [3,11,8941] (.B 1231764727 (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,7,13,4549,9241] (.W 8589934593 [3,5,7,19] .L))) (.W 2147483649 [3,5,17] (.W 4294967297 [3,7,13,4549] (.W 8589934593 [3,5,7,19] .L)))) (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,13,4549,9241] (.W 8589934593 [3,5,7,19,18517] .L))) (.W 2147483649 [3,5,17] (.W 4294967297 [3,13,4549] .L)))))))) (.B 191472811 (.W 268435457 [3,11] (.W 536870913 [3,5,13,17,233] (.W 1073741825 [3,29,8941] (.B 1531782487 (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,7,13,9241] .L)) (.W 2147483649 [3,5,17] (.W 4294967297 [3,7,13] .L))) (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,13,9241] .L)) (.W 2147483649 [3,5,17] (.W 4294967297 [3,13] .L))))))) (.W 268435457 [3,11] (.W 536870913 [3,5,13,233] (.W 1073741825 [3,11,29,8941] (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L)))))))))) (by decide +kernel)
private theorem p588 : G l473 l471 67108865 := L (.W 134217729 [3,5,7,11,31] (.B 153970591 .U (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,13,43,233] (.W 1073741825 [3,19,29] (.B 2147483647 (.W 2147483649 [3,5,197,14923] (.W 4294967297 [3,5,13,151,9241,33601] (.W 8589934593 [3,5,7,19,23,28817] .L))) (.W 2147483649 [3,5,197,14923] (.W 4294967297 [3,5,13,151,33601] .L))))) (.W 536870913 [3,5,13,43,233] (.W 1073741825 [3,19,29] (.B 2147483647 (.W 2147483649 [3,5,7,197,14923] (.W 4294967297 [3,5,13,151,9241,33601] .L)) (.W 2147483649 [3,5,7,197,14923] (.W 4294967297 [3,5,13,151,33601] .L))))))))) (by decide +kernel)
private theorem p589 : G l475 l474 134217729 := L (.W 268435457 [3,5,7,1223,3221,4219] (.B 536866807 (.W 536870913 [3,5,13,23,31,47,103,233,2551,5011] (.B 765891263 (.W 1073741825 [3,29] (.B 1231764727 (.B 2147483647 (.W 2147483649 [3,5,17] (.B 3063565051 (.W 4294967297 [3,5,7,9241] .L) (.W 4294967297 [3,5,7,9241] .L))) (.W 2147483649 [3,5,17] (.B 3063565051 (.W 4294967297 [3,5,7] .L) (.W 4294967297 [3,5,7] .L)))) (.B 2147483647 (.W 2147483649 [3,5,17] (.B 3063565051 (.W 4294967297 [3,5,9241] .L) (.W 4294967297 [3,5,9241] .L))) (.W 2147483649 [3,5,17] .L)))) (.W 1073741825 [3,5,11,19,29,37,43,113,51349] (.B 1231764727 (.B 1610416127 (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,5,7,151,9241] .L)) (.W 2147483649 [3,5,17] (.W 4294967297 [3,5,7,151] .L))) (.B 2147483647 (.W 2147483649 [3,5,7,11,17,14923] (.W 4294967297 [3,5,7,43,151,431,691,9241,33601] .L)) (.W 2147483649 [3,5,7,11,17,14923] (.W 4294967297 [3,5,7,43,151,431,691,33601] .L)))) (.B 1610416127 (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,5,151,9241] .L)) (.W 2147483649 [3,5,17] (.W 4294967297 [3,5,151] .L))) (.B 2147483647 (.W 2147483649 [3,5,7,11,17,14923] (.W 4294967297 [3,5,7,43,151,431,691,9241,33601] .L)) (.W 2147483649 [3,5,7,11,17,14923] (.W 4294967297 [3,5,7,43,151,431,691,33601] .L)))))))) (.W 536870913 [3,5,13,23,31,47,103,233,2551,5011] (.B 765891263 (.W 1073741825 [3] (.B 1231764727 (.B 2147483647 (.W 2147483649 [3,5,7,17] (.B 3063565051 (.W 4294967297 [3,7,9241] .L) (.W 4294967297 [3,7,9241] .L))) (.W 2147483649 [3,5,7,17] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,17] .L) (.W 2147483649 [3,5,7,17] .L)))) (.B 805300211 (.W 1073741825 [3,19] (.B 1231764727 (.B 2147483647 (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,7,151,9241,33601] .L)) (.W 2147483649 [3,5,17,14923] .L)) (.B 2147483647 (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,7,151,9241,33601] .L)) (.W 2147483649 [3,5,17,14923] .L)))) (.W 1073741825 [3,5,11,19,37,43,113,51349] (.B 1231764727 (.B 1610416127 (.B 2147483647 (.W 2147483649 [3,5,7,17] (.W 4294967297 [3,5,7,151,9241] .L)) (.W 2147483649 [3,5,7,17] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,11,17,71,14923] (.W 4294967297 [3,5,7,43,73,151,431,9241,33601] .L)) (.W 2147483649 [3,5,7,11,17,71,14923] .L))) (.B 1610416127 (.B 2147483647 (.W 2147483649 [3,5,7,17] .L) (.W 2147483649 [3,5,7,17] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,11,17,71,14923] .L) (.W 2147483649 [3,5,7,11,17,71,14923] .L)))))))))) (by decide +kernel)
private theorem p590 : G l472 l476 134217729 := L (.W 268435457 [3,5,7,19,1223,3221,4219] (.B 536866807 (.W 536870913 [3,5,13,31,47,103,233,2551,5011] (.B 765891263 (.W 1073741825 [3,29] .L) (.W 1073741825 [3,7,11,19,29,37,43,113,51349] (.B 1610416127 (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,11,17,12301,14923] .L) (.W 2147483649 [3,5,7,11,17,12301,14923] .L)))))) (.W 536870913 [3,5,13,31,47,103,233,2551,5011] (.B 765891263 (.W 1073741825 [3,29] .L) (.B 805300211 (.W 1073741825 [3,19,29] .L) (.W 1073741825 [3,7,11,19,29,37,43,113,51349] (.B 1610416127 .L (.B 2147483647 (.W 2147483649 [3,5,7,11,17,71,12301,14923] .L) (.W 2147483649 [3,5,7,11,17,71,12301,14923] .L))))))))) (by decide +kernel)
private theorem p591 : G l472 l474 134217729 := B 153970591 (by decide) p589 p590
private theorem p592 : G l472 l474 67108865 := W [3,5,7,11,13,19,31,37,6761] (by decide +kernel) p591
private theorem p593 : G l472 l471 67108865 := B 100663097 (by decide) p588 p592
private theorem p594 : G l472 l471 33554433 := W [3,7,11,13,29,47,61,1201,7669] (by decide +kernel) p593
private theorem p595 : G l469 l477 33554433 := L (.W 67108865 [3,7,11,13,29,47,61,97,1201,7669] (.B 100663097 (.W 134217729 [3,5,7,11,349] (.B 153970591 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,13,23,43,233] (.W 1073741825 [3,19,8941] (.B 1231764727 (.B 2042610463 .L (.B 2147205121 .L (.B 2147483647 (.W 2147483649 [3,5,197,14923] .L) (.W 2147483649 [3,5,197,14923] .L)))) (.B 2042610463 .L (.B 2147205121 .L (.B 2147483647 (.W 2147483649 [3,5,197,14923] .L) (.W 2147483649 [3,5,197,14923] .L)))))))) (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,13,43,233] (.W 1073741825 [3,19,29,8941] .L))))) (.W 134217729 [3,5,7,11,13,19,37,349,6761] (.B 153970591 (.W 268435457 [3,5,7,11,1223,3221,4219] (.B 402650111 (.W 536870913 [3,5,13,23,233] (.W 1073741825 [3,19] .L)) (.W 536870913 [3,5,13,23,31,47,103,233,2551,5011,14821] (.B 765891263 (.W 1073741825 [3,8941] .L) (.W 1073741825 [3,5,7,11,19,37,43,113,4297,8941,51349] .L))))) (.W 268435457 [3,5,7,11,19,1223,3221,4219] (.B 402650111 (.W 536870913 [3,5,13,233] (.W 1073741825 [3,19,29] .L)) (.W 536870913 [3,5,13,31,47,103,233,2551,5011,14821] (.B 765891263 .L (.W 1073741825 [3,7,11,19,29,37,43,113,4297,8941,51349] .L))))))))) (by decide +kernel)
private theorem p596 : G l469 l471 33554433 := B 67108351 (by decide) p594 p595
private theorem p597 : G l469 l468 33554433 := B 47868203 (by decide) p587 p596
private theorem p598 : G l469 l468 16777217 := W [3,5,11,19,31,43,233,787,2357] (by decide +kernel) p597
private theorem p599 : G l469 l468 8388609 := W [3,5,11,31,71,1531] (by decide +kernel) p598
private theorem p600 : G l464 l478 8388609 := L (.W 16777217 [3,5,11,31,47,71,1531] (.W 33554433 [3,5,11,19,31,43,233,787,2357] (.B 47868203 (.B 67108351 (.W 67108865 [3,5,61] (.W 134217729 [3,5,7,31] (.B 153970591 (.B 191472811 (.W 268435457 [3,7] (.B 536866807 (.W 536870913 [3,13,17,23,233] .L) (.W 536870913 [3,13,17,23,233] .L))) (.W 268435457 [3,7] (.B 536866807 (.W 536870913 [3,13,23,233] .L) (.W 536870913 [3,13,23,233] .L)))) (.B 191472811 (.W 268435457 [3,7] (.B 536866807 (.W 536870913 [3,13,17,233] .L) (.W 536870913 [3,13,17,233] .L))) (.W 268435457 [3,7] .L))))) (.W 67108865 [3,5,61] (.W 134217729 [3,5,7] (.B 153970591 (.B 191472811 (.W 268435457 [3,7,11] .L) (.W 268435457 [3,7,11] .L)) (.B 191472811 (.W 268435457 [3,7,11] .L) (.W 268435457 [3,7,11] .L)))))) (.B 67108351 (.W 67108865 [3,5,7,11,13,19,29,47,61,1201,7669] (.W 134217729 [3,5,7,11,13,17,31,37,6761] (.B 153970591 (.W 268435457 [3,5,7,29,1223,3221,4219] .L) (.W 268435457 [3,5,7,19,29,1223,3221,4219] .L)))) (.W 67108865 [3,5,7,11,13,19,29,47,61,97,1201,7669] (.W 134217729 [3,5,7,11,13,17,37,349,6761] (.B 153970591 (.W 268435457 [3,5,7,11,29,1223,3221,4219] .L) (.W 268435457 [3,5,7,11,19,29,1223,3221,4219] .L)))))))) (by decide +kernel)
private theorem p601 : G l464 l468 8388609 := B 16777183 (by decide) p599 p600
private theorem p602 : G l464 l466 8388609 := B 15377657 (by decide) p586 p601
private theorem p603 : G l464 l463 8388609 := B 9623161 (by decide) p585 p602
private theorem p604 : G l464 l463 4194305 := W [3,5,7,13,23,47,1873] (by decide +kernel) p603
private theorem p605 : G l411 l479 4194305 := L (.W 8388609 [3,5,7,13,23,47,1873] (.B 15377657 (.B 16777183 (.W 16777217 [3,5,71,1531] (.W 33554433 [3,5,31,37] (.B 67108351 (.W 67108865 [3,11,47,59] (.W 134217729 [3,7,11,13,19,31] .L)) (.W 67108865 [3,11,47,59] (.W 134217729 [3,7,11,13,19,349] .L))))) (.W 16777217 [3,5,71,1531] (.W 33554433 [3,5,31,37] (.B 67108351 (.W 67108865 [3,5,11,47,59] (.W 134217729 [3,7,11,13,31] .L)) (.W 67108865 [3,5,11,47,59] (.W 134217729 [3,7,11,13,349] .L)))))) (.B 16777183 (.W 16777217 [3,5,11,31,71,1531] (.W 33554433 [3,5,7,11,19,31,37,43,233,787,2357] (.B 47868203 (.B 67108351 (.W 67108865 [3] (.W 134217729 [3,5,7,13,19,31] .L)) (.W 67108865 [3] .L)) (.B 67108351 (.W 67108865 [3,7,11,13,47,1201,7669] (.B 100663097 (.W 134217729 [3,5,7,11,13,31] .L) (.W 134217729 [3,5,7,11,13,19,31,37,6761] .L))) (.W 67108865 [3,7,11,13,47,97,1201,7669] (.B 100663097 (.W 134217729 [3,5,7,11,13,349] .L) (.W 134217729 [3,5,7,11,13,19,37,349,6761] .L))))))) (.W 16777217 [3,5,11,31,47,71,1531] (.W 33554433 [3,5,7,11,19,31,37,43,233,787,2357] (.B 47868203 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5,7,11,13,19,47,1201,7669] .L) (.W 67108865 [3,5,7,11,13,19,47,97,1201,7669] .L)))))))) (by decide +kernel)
private theorem p606 : G l411 l463 4194305 := B 4811581 (by decide) p604 p605
private theorem p607 : G l411 l463 2097153 := W [3,5,7,11,13,61,113] (by decide +kernel) p606
private theorem p608 : G l411 l413 2097153 := B 4194271 (by decide) p584 p607
private theorem p609 : G l411 l409 2097153 := B 3145721 (by decide) p518 p608
private theorem p610 : G l482 l480 2097153 := L (.W 4194305 [3,7] (.B 4811581 .U (.W 8388609 [3,7,47] (.W 16777217 [3,5,19,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,31,37] (.W 67108865 [3,5,11,17] (.W 134217729 [3,7,13] (.B 156019207 (.B 201326143 (.W 268435457 [3,5,7] (.W 536870913 [3,5,17,41,233] .L)) (.W 268435457 [3,5,7] (.W 536870913 [3,17,41,233] .L))) (.B 201326143 (.W 268435457 [3,5,7] (.W 536870913 [3,5,17,233] .L)) (.W 268435457 [3,5,7] (.W 536870913 [3,17,233] .L))))))) (.W 33554433 [3,31,37] (.W 67108865 [3,5,11] (.W 134217729 [3,7,13,229] (.B 156019207 (.B 201326143 (.W 268435457 [3,7] .L) (.W 268435457 [3,7] .L)) (.B 201326143 (.W 268435457 [3,7] .L) (.W 268435457 [3,7] .L))))))) (.B 33554167 (.W 33554433 [3,5,31,37] (.B 41007103 (.W 67108865 [3,5,11,17,47] (.W 134217729 [3,5,7,11,13] (.B 201326143 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L)))) (.W 67108865 [3,5,11,17,47] (.W 134217729 [3,7,11,13] (.B 201326143 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L)))))) (.W 33554433 [3,5,31,37] (.B 41007103 (.W 67108865 [3,5,11,47] (.W 134217729 [3,5,7,11,13,229] (.B 201326143 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L)))) (.W 67108865 [3,5,11,47] (.W 134217729 [3,7,11,13,229] .L)))))))))) (by decide +kernel)
private theorem p611 : G l487 l483 33554433 := L .U (by decide +kernel)
private theorem p612 : G l489 l488 67108865 := L .U (by decide +kernel)
private theorem p613 : G l491 l490 134217729 := L (.B 201326143 .U (.W 268435457 [3,7,11] (.W 536870913 [3,7,41,233] (.W 1073741825 [3,5,19,8941] (.B 1231764607 (.B 2147205121 (.B 2147483647 .U (.W 2147483649 [3,5] (.W 4294967297 [3,11,151,227] (.W 8589934593 [3,7,23] (.W 17179869185 [3,5,67] (.W 34359738369 [3,5,31] (.W 68719476737 [3,19,373,1487] .L))))))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,13,151,227,9241,33601] (.W 8589934593 [3,7,13,23] (.W 17179869185 [3,5,7,61] (.W 34359738369 [3,5,31,53] (.B 68718952447 (.W 68719476737 [3,11,17,19,1487] (.W 137438953473 [3,7,17,31,223] .L)) (.W 68719476737 [3,11,17,19,1487] (.W 137438953473 [3,7,17,223,619] .L)))))))) (.W 2147483649 [3,5] (.W 4294967297 [3,13,151,227,33601] (.W 8589934593 [3,7,13,23] (.W 17179869185 [3,5,7,61] (.W 34359738369 [3,5,31,53] .L))))))) (.B 2147205121 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,11,227,9241] (.W 8589934593 [3,7,23,113] (.W 17179869185 [3,5,67] (.W 34359738369 [3,5,7,31] .L))))) (.W 2147483649 [3,5] (.W 4294967297 [3,11,227] (.W 8589934593 [3,7,23,113] (.W 17179869185 [3,5,67] .L))))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,13,227,9241,33601] (.W 8589934593 [3,7,13,23,113] (.W 17179869185 [3,5,7,61] .L)))) (.W 2147483649 [3,5] (.W 4294967297 [3,13,227,33601] (.W 8589934593 [3,7,13,23,113] (.W 17179869185 [3,5,7,61] .L))))))))))) (by decide +kernel)
private theorem p614 : G l486 l492 134217729 := L (.B 201326143 (.W 268435457 [3,7,11] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,7,19,8941] (.B 1231764607 (.B 2147205121 (.B 2147483647 (.W 2147483649 [3,11] (.W 4294967297 [3,11,29,151,9241] (.W 8589934593 [3,5,7] (.B 9985229311 (.W 17179869185 [3,5,67] .L) (.W 17179869185 [3,5,67] .L))))) (.W 2147483649 [3,11] (.W 4294967297 [3,11,29,151] (.W 8589934593 [3,5,7] .L)))) (.B 2147483647 (.W 2147483649 [3,11] (.W 4294967297 [3,13,29,151,9241,33601] (.W 8589934593 [3,5,7,13] (.B 9985229311 (.W 17179869185 [3,5,7,61] .L) (.W 17179869185 [3,5,7,61] .L))))) (.W 2147483649 [3,11] (.W 4294967297 [3,13,29,151,33601] (.W 8589934593 [3,5,7,13] .L))))) (.B 2147205121 (.B 2147483647 (.W 2147483649 [3,11] (.W 4294967297 [3,11,29,9241] (.W 8589934593 [3,5,7,113] .L))) (.W 2147483649 [3,11] (.W 4294967297 [3,11,29] (.W 8589934593 [3,5,7,113] .L)))) (.B 2147483647 (.W 2147483649 [3,11] (.W 4294967297 [3,13,29,9241,33601] (.W 8589934593 [3,5,7,13,113] .L))) (.W 2147483649 [3,11] (.W 4294967297 [3,13,29,33601] (.W 8589934593 [3,5,7,13,113] .L))))))))) (.W 268435457 [3,7,11] (.W 536870913 [3,7,233] (.W 1073741825 [3,5,7,19,8941] (.B 1231764607 (.B 2147205121 (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,11,29,151,227,9241] .L)) (.W 2147483649 [3] .L)) (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,13,29,151,227,9241,33601] .L)) (.W 2147483649 [3] .L))) (.B 2147205121 (.B 2147483647 (.W 2147483649 [3] .L) (.W 2147483649 [3] .L)) (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,13,29,227,9241,33601] .L)) (.W 2147483649 [3] .L)))))))) (by decide +kernel)
private theorem p615 : G l486 l490 134217729 := B 156019207 (by decide) p613 p614
private theorem p616 : G l486 l490 67108865 := W [3,7] (by decide +kernel) p615
private theorem p617 : G l486 l488 67108865 := B 76985287 (by decide) p612 p616
private theorem p618 : G l486 l488 33554433 := W [3,5,11] (by decide +kernel) p617
private theorem p619 : G l486 l483 33554433 := B 67108351 (by decide) p611 p618
private theorem p620 : G l486 l483 16777217 := W [3,31,1571] (by decide +kernel) p619
private theorem p621 : G l494 l493 33554433 := L (.B 67108351 (.W 67108865 [3,5,11,47] (.B 76985287 (.W 134217729 [3,5,7,11,31] (.B 201326143 (.W 268435457 [3,5,7,43] (.B 536866807 (.W 536870913 [3,5,233,307] (.W 1073741825 [3,5,19,29] (.B 2147483647 .U (.W 2147483649 [3,5,11,14923] (.W 4294967297 [3,5,379,33601] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,7,59] (.W 34359738369 [3,5,7,31] (.W 68719476737 [3,5,7,11,283] (.W 137438953473 [3,5,7,223,118691] (.B 159763673287 (.W 274877906945 [3,5,7,23] .L) (.B 261456134143 (.W 274877906945 [3,5,7,23] .L) (.W 274877906945 [3,5,7,23,67] .L))))))))))))) (.W 536870913 [3,5,233,307] (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,7,11,14923] (.W 4294967297 [3,5,379,9241,33601] (.W 8589934593 [3,5,7,761] (.W 17179869185 [3,5,7] .L)))) (.W 2147483649 [3,5,7,11,14923] (.W 4294967297 [3,5,379,33601] (.W 8589934593 [3,5,7,761] .L)))))))) (.W 268435457 [3,5,7,43] (.B 536866807 (.W 536870913 [3,5,233,307] (.W 1073741825 [3,5,19,29] (.B 2147483647 (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,227,379,9241,33601] .L)) (.W 2147483649 [3,5,14923] (.W 4294967297 [3,5,227,379,33601] .L))))) (.W 536870913 [3,5,233,307] (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,227,379,9241,33601] .L)) (.W 2147483649 [3,5,7,14923] (.W 4294967297 [3,5,227,379,33601] .L))))))))) (.W 134217729 [3,5,7,11,31] (.B 201326143 (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,7,233,307] (.W 1073741825 [3,19,29] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,5,11,14923] .L) (.W 2147483649 [3,5,11,14923] .L)) (.B 2147483647 (.W 2147483649 [3,5,11,14923] .L) (.W 2147483649 [3,5,11,14923] .L))))) (.W 536870913 [3,5,7,233,307] (.W 1073741825 [3,19] .L)))) (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,7,233,307] (.W 1073741825 [3,5,19,29] .L)) (.W 536870913 [3,5,7,233,307] (.W 1073741825 [3,5,19] .L)))))))) (.W 67108865 [3,5,11,47] (.B 76985287 (.W 134217729 [3,5,7,11,349] (.B 201326143 (.W 268435457 [3,5,7,11,43] (.W 536870913 [3,5,233,307] (.W 1073741825 [3,5,19,8941] .L))) (.W 268435457 [3,5,7,11,43] (.W 536870913 [3,5,233,307] (.W 1073741825 [3,5,19,8941] .L))))) (.W 134217729 [3,5,7,11,349] (.B 201326143 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,233,307] .L)) (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,233,307] .L))))))) (by decide +kernel)
private theorem p622 : G l485 l495 33554433 := L (.B 67108351 (.W 67108865 [3,5,11,47] (.B 76985287 (.W 134217729 [3,7,11,13,31] (.B 201326143 (.W 268435457 [3,5,7,43] (.B 536866807 (.W 536870913 [3,5,233,251] (.W 1073741825 [3,5,19,23,29] .L)) (.W 536870913 [3,5,233,251] (.W 1073741825 [3,5,19,23] .L)))) (.W 268435457 [3,5,7,43] (.B 536866807 (.W 536870913 [3,5,233,251] (.W 1073741825 [3,5,19,23,29] .L)) (.W 536870913 [3,5,233,251] .L))))) (.W 134217729 [3,7,11,13,31] (.B 201326143 (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,7,233,251] .L) (.W 536870913 [3,5,7,233,251] .L))) (.W 268435457 [3,5,7] (.B 536866807 (.W 536870913 [3,5,7,233,251] .L) (.W 536870913 [3,5,7,233,251] .L))))))) (.W 67108865 [3,5,11,47] (.B 76985287 (.W 134217729 [3,7,11,13,349] (.B 201326143 (.W 268435457 [3,5,7,11,43] (.W 536870913 [3,5,233,251] .L)) (.W 268435457 [3,5,7,11,43] (.W 536870913 [3,5,233,251] .L)))) (.W 134217729 [3,7,11,13,349] (.B 201326143 (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,233,251] .L)) (.W 268435457 [3,5,7,11] (.W 536870913 [3,5,7,233,251] .L))))))) (by decide +kernel)
private theorem p623 : G l485 l493 33554433 := B 41007103 (by decide) p621 p622
private theorem p624 : G l485 l493 16777217 := W [3,5,31,1571] (by decide +kernel) p623
private theorem p625 : G l485 l483 16777217 := B 19502401 (by decide) p620 p624
private theorem p626 : G l485 l483 8388609 := W [3,5,19,71,1531] (by decide +kernel) p625
private theorem p627 : G l484 l496 8388609 := L (.W 16777217 [3,5,19,71,1531] (.B 19502401 (.W 33554433 [3,31] (.B 67108351 (.W 67108865 [3,5,11,61] (.W 134217729 [3,7,31] (.B 153970591 (.B 156019207 (.B 201326143 (.W 268435457 [3,7] .L) (.W 268435457 [3,7] .L)) (.B 201326143 (.W 268435457 [3,7] .L) (.W 268435457 [3,7] .L))) (.B 156019207 (.B 201326143 (.W 268435457 [3,7] .L) (.W 268435457 [3,7] .L)) (.B 201326143 (.W 268435457 [3,7] .L) (.W 268435457 [3,7] .L)))))) (.W 67108865 [3,5,11,61] (.W 134217729 [3,7] .L)))) (.W 33554433 [3,5,31] (.B 41007103 (.B 67108351 (.W 67108865 [3,5,11,47,61] (.W 134217729 [3,5,7,11,31] .L)) (.W 67108865 [3,5,11,47,61] (.W 134217729 [3,5,7,11,349] .L))) (.B 67108351 (.W 67108865 [3,5,11,47,61] (.W 134217729 [3,7,11,13,31] .L)) (.W 67108865 [3,5,11,47,61] (.W 134217729 [3,7,11,13,349] .L))))))) (by decide +kernel)
private theorem p628 : G l484 l483 8388609 := B 9623161 (by decide) p626 p627
private theorem p629 : G l484 l483 4194305 := W [3,7,47] (by decide +kernel) p628
private theorem p630 : G l481 l497 4194305 := L (.W 8388609 [3,7,47] (.W 16777217 [3,5,19,71,1531] (.B 19502401 (.W 33554433 [3,31,37] (.B 67108351 (.W 67108865 [3,5,11] .L) (.W 67108865 [3,5,11] .L))) (.W 33554433 [3,5,31,37] (.B 41007103 (.B 67108351 (.W 67108865 [3,5,11,47] .L) (.W 67108865 [3,5,11,47] .L)) (.B 67108351 (.W 67108865 [3,5,11,47] .L) (.W 67108865 [3,5,11,47] .L))))))) (by decide +kernel)
private theorem p631 : G l481 l483 4194305 := B 4811581 (by decide) p629 p630
private theorem p632 : G l481 l483 2097153 := W [3,7] (by decide +kernel) p631
private theorem p633 : G l481 l480 2097153 := B 4194271 (by decide) p610 p632
private theorem p634 : G l503 l498 16777217 := L (.B 33554167 .U (.W 33554433 [3,5,19,31,787,1571] (.W 67108865 [3,5,11,1201,2707,7669] (.B 76985287 (.B 100663097 (.W 134217729 [3,7,229] (.B 156019207 .U (.W 268435457 [3,7,43] (.W 536870913 [3,7,43,233] (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,31,197] (.W 4294967297 [3,29,379,9241,33601] .L)) (.W 2147483649 [3,31,197] (.W 4294967297 [3,29,379,33601] .L)))))))) (.W 134217729 [3,5,7,19,41,229,6761] (.B 156019207 (.W 268435457 [3,5,7,13,43,1223] (.W 536870913 [3,5,7,41,47,103,233,2551,2749] (.B 936115241 (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,17,31] (.B 3744460963 (.W 4294967297 [3,379,9241,33601] .L) (.W 4294967297 [3,379,9241,33601] .L))) (.W 2147483649 [3,17,31] .L))) (.W 1073741825 [3,5,11,19,53,113,3037,51349] (.B 1610416127 (.B 2147483647 (.W 2147483649 [3,5,17,31] (.W 4294967297 [3,379,9241] .L)) (.W 2147483649 [3,5,17,31] .L)) (.B 1610600063 (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,379,9241,33601] .L)) (.W 2147483649 [3,5,17] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,17,31,61] (.B 3221200127 .L (.W 4294967297 [3,5,13,379,431,9241,33601] .L))) (.W 2147483649 [3,5,7,17,31,61] .L)))))))) (.W 268435457 [3,5,7,13,29,43,1223] (.W 536870913 [3,5,7,11,47,103,233,2551,2749] (.B 936115247 (.W 1073741825 [3,5,19] .L) (.W 1073741825 [3,5,7,11,19,53,113,3037,51349] (.B 1610416127 .L (.B 1610600063 .L (.B 2147483647 (.W 2147483649 [3,5,7,17,31] .L) (.W 2147483649 [3,5,7,17,31] .L))))))))))) (.B 100663097 (.W 134217729 [3,7,229] (.B 156019207 (.W 268435457 [3,7] (.W 536870913 [3,7,41,43,233] (.W 1073741825 [3,19] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,5,31,197] .L) (.W 2147483649 [3,5,31,197] .L)) (.B 2147483647 (.W 2147483649 [3,5,31,197] .L) (.W 2147483649 [3,5,31,197] .L)))))) (.W 268435457 [3,7] (.W 536870913 [3,7,43,233] (.W 1073741825 [3,7,19] .L))))) (.W 134217729 [3,5,7,19,41,107,229,6761] (.B 156019207 (.W 268435457 [3,5,7,13,17,1223] (.B 461911727 (.W 536870913 [3,5,7,41,233] (.W 1073741825 [3,19] .L)) (.W 536870913 [3,5,7,41,47,103,233,2551] (.B 936115241 (.W 1073741825 [3,19] .L) (.W 1073741825 [3,5,11,19,113,3037,51349] .L))))) (.W 268435457 [3,5,7,13,17,29,1223] (.B 461911727 (.W 536870913 [3,5,7,233] (.W 1073741825 [3,7,19] .L)) (.W 536870913 [3,5,7,11,47,103,233,2551] (.B 936115247 .L (.W 1073741825 [3,5,7,11,19,113,3037,51349] .L)))))))))))) (by decide +kernel)
private theorem p635 : G l505 l504 16777217 := L (.B 33554167 (.W 33554433 [3,5,31,1571] (.W 67108865 [3,11,17,47] (.B 76985287 (.B 123021307 .U (.W 134217729 [3,7,11,19] (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,11,233] (.B 1073733343 (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,7,17,14923] (.W 4294967297 [3,5,379,9241,33601] (.W 8589934593 [3,5,7,17,40697] .L))) (.W 2147483649 [3,5,7,17,14923] (.W 4294967297 [3,5,379,33601] (.W 8589934593 [3,5,7,17,40697] .L))))) (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,7,17,14923] (.W 4294967297 [3,5,379,9241,33601] (.W 8589934593 [3,5,7,40697] .L))) (.W 2147483649 [3,7,17,14923] (.W 4294967297 [3,5,379,33601] .L))))))))) (.B 123021307 (.W 134217729 [3,7,11,19] (.W 268435457 [3,5,7,239] (.W 536870913 [3,5,7,233] (.B 1073733343 (.W 1073741825 [3,5,19] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,17,151,9241,33601] .L)) (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,17,151,33601] .L))) (.B 2147483647 (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,17,9241,33601] .L)) (.W 2147483649 [3,5,17,14923] .L)))) (.W 1073741825 [3,5,19] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,17,14923] (.W 4294967297 [3,5,17,151,9241,33601] .L)) (.W 2147483649 [3,17,14923] .L)) (.B 2147483647 (.W 2147483649 [3,17,14923] (.W 4294967297 [3,5,17,9241,33601] .L)) (.W 2147483649 [3,17,14923] .L)))))))) (.W 134217729 [3,7,11,19] (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,11,233] (.B 1073733343 (.W 1073741825 [3,19] .L) (.W 1073741825 [3,19] .L))))))))) (.W 33554433 [3,5,31,1571] (.W 67108865 [3,11,47] (.B 76985287 (.B 123021307 (.W 134217729 [3,7,11,19,229] (.W 268435457 [3,5,7,43,239] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,19] .L)))) (.W 134217729 [3,7,11,19,229] (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,7,11,233] .L)))) (.B 123021307 (.W 134217729 [3,7,11,19,229] (.W 268435457 [3,5,7,239] (.W 536870913 [3,5,7,233] .L))) (.W 134217729 [3,7,11,19,229] (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,11,233] .L)))))))) (by decide +kernel)
private theorem p636 : G l509 l506 33554433 := L (.W 67108865 [3,17] (.B 76985287 .U (.W 134217729 [3,5,7,19] (.B 191472811 .U (.W 268435457 [3,5] (.W 536870913 [3,5,7,233,307] (.B 1073733343 (.W 1073741825 [3,11] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,151,4549,9241] (.W 8589934593 [3,5,7,17] (.W 17179869185 [3,5,163] .L)))) (.W 2147483649 [3,5,17] (.W 4294967297 [3,151,4549] (.W 8589934593 [3,5,7,17] .L)))) (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,4549,9241] (.W 8589934593 [3,5,7,17,113] .L))) (.W 2147483649 [3,5,17] (.W 4294967297 [3,4549] (.W 8589934593 [3,5,7,17,113] .L)))))) (.W 1073741825 [3,11] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,5,151,4549,9241] (.W 8589934593 [3,5,7] .L))) (.W 2147483649 [3,5,17] (.W 4294967297 [3,5,151,4549] (.W 8589934593 [3,5,7] .L)))) (.B 2147483647 (.W 2147483649 [3,5,17] (.W 4294967297 [3,5,4549,9241] (.W 8589934593 [3,5,7,113] .L))) (.W 2147483649 [3,5,17] (.W 4294967297 [3,5,4549] .L)))))))))))) (by decide +kernel)
private theorem p637 : G l512 l510 67108865 := L (.W 134217729 [3,5,7,11] (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,43,233,307] (.B 1073733343 (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,197,14923] (.W 4294967297 [3,5,379,9241,33601] (.W 8589934593 [3,5,7,17,23] (.W 17179869185 [3,5,7] (.B 25769752831 (.W 34359738369 [3,5,7,31] (.W 68719476737 [3,5,7,11,17,283] .L)) (.W 34359738369 [3,5,7,31] .L)))))) (.W 2147483649 [3,5,197,14923] (.W 4294967297 [3,5,379,33601] (.W 8589934593 [3,5,7,17,23] (.W 17179869185 [3,5,7] .L)))))) (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,197,14923] (.W 4294967297 [3,5,379,9241,33601] (.W 8589934593 [3,5,7,23] (.W 17179869185 [3,5,7,17] .L)))) (.W 2147483649 [3,5,197,14923] (.W 4294967297 [3,5,379,33601] (.W 8589934593 [3,5,7,23] .L))))))))) (by decide +kernel)
private theorem p638 : G l511 l513 67108865 := L (.W 134217729 [3,5,7,11,13,19,6761] (.B 201325001 (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,233,307] (.B 805300003 (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,379,9241,33601] .L)) (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,379,33601] .L)))) (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,379,9241,33601] .L)) (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,379,33601] .L))))))) (.B 246042617 (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,233] (.B 1073733343 (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,41,379,9241,33601] .L)) (.W 2147483649 [3,5,17,14923] (.W 4294967297 [3,5,41,379,33601] .L)))) (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,17,14923] (.W 4294967297 [3,5,41,379,9241,33601] .L)) (.W 2147483649 [3,17,14923] .L)))))) (.W 268435457 [3,5,7,43,1223,4219] (.W 536870913 [3,5,7,31,47,103,233,307,2551,2749,5011] (.B 765891263 (.B 1073733343 (.W 1073741825 [3,5] (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L))) (.W 1073741825 [3,5] (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L)))) (.B 805300007 (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,5,17,14923] .L) (.W 2147483649 [3,5,17,14923] .L))) (.B 1073733343 (.W 1073741825 [3,5,11,19,37,53,113,677,51349] (.B 1610416127 (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,11,17,23,14923] .L) (.W 2147483649 [3,5,7,11,17,23,14923] .L)))) (.W 1073741825 [3,5,11,19,37,53,113,677,51349] (.B 1610416127 (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,11,17,23,14923] .L) (.W 2147483649 [3,5,7,11,17,23,14923] .L)))))))))))) (by decide +kernel)
private theorem p639 : G l511 l510 67108865 := B 100663097 (by decide) p637 p638
private theorem p640 : G l508 l514 67108865 := L (.B 100663097 (.W 134217729 [3,5,7,11] (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,43,233,307] (.B 1073733343 (.W 1073741825 [3,19] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,5,197,14923] .L) (.W 2147483649 [3,5,197,14923] .L)) (.B 2147483647 (.W 2147483649 [3,5,197,14923] .L) (.W 2147483649 [3,5,197,14923] .L)))) (.W 1073741825 [3,19] .L))))) (.W 134217729 [3,5,7,11,13,19,107,6761] (.B 201325001 (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,233,307] (.B 805300003 (.W 1073741825 [3,19] .L) (.W 1073741825 [3,19] .L)))) (.B 246042617 (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,233] (.B 1073733343 (.W 1073741825 [3,7,19] .L) (.W 1073741825 [3,7,19] .L)))) (.W 268435457 [3,5,7,17,1223,4219] (.B 461911727 (.W 536870913 [3,5,233,307] (.B 1073733343 (.W 1073741825 [3,19] .L) (.W 1073741825 [3,19] .L))) (.W 536870913 [3,5,7,31,47,103,233,307,2551,5011] (.B 765891263 (.B 1073733343 (.W 1073741825 [3] .L) (.W 1073741825 [3] .L)) (.B 805300007 (.W 1073741825 [3,19] .L) (.B 1073733343 (.W 1073741825 [3,5,11,19,37,113,677,51349] .L) (.W 1073741825 [3,5,11,19,37,113,677,51349] .L))))))))))) (by decide +kernel)
private theorem p641 : G l508 l510 67108865 := B 76985287 (by decide) p639 p640
private theorem p642 : G l508 l510 33554433 := W [3,5,11,13,17,47,1201,7669] (by decide +kernel) p641
private theorem p643 : G l508 l506 33554433 := B 47868203 (by decide) p636 p642
private theorem p644 : G l507 l515 33554433 := L (.B 47868203 (.W 67108865 [3,17] (.B 76985287 (.W 134217729 [3,7,19] (.B 191472811 (.W 268435457 [3,5,43] (.W 536870913 [3,5,17,233] (.B 1073733343 (.W 1073741825 [3,5,23] (.B 1531782487 (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L)) (.B 2147483647 (.W 2147483649 [3,5,17] .L) (.W 2147483649 [3,5,17] .L)))) (.W 1073741825 [3,5,23] (.B 1531782487 (.B 2147483647 (.W 2147483649 [3,17] .L) (.W 2147483649 [3,17] .L)) (.B 2147483647 (.W 2147483649 [3,17] .L) (.W 2147483649 [3,17] .L))))))) (.W 268435457 [3,5,43] (.W 536870913 [3,5,233] (.B 1073733343 (.W 1073741825 [3,5,11,23] .L) (.W 1073741825 [3,5,11,23] .L)))))) (.W 134217729 [3,7,19] (.B 191472811 (.W 268435457 [3,5] (.W 536870913 [3,5,7,17,233] (.B 1073733343 (.W 1073741825 [3,23] .L) (.W 1073741825 [3,23] .L)))) (.W 268435457 [3,5] (.W 536870913 [3,5,7,233] .L)))))) (.W 67108865 [3,5,11,13,17,47,1201,7669] (.B 76985287 (.B 100663097 (.W 134217729 [3,7,11,13] (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,43,233,251] (.B 1073733343 (.W 1073741825 [3,5,19,23] .L) (.W 1073741825 [3,5,19,23] .L))))) (.B 117014411 (.W 134217729 [3,7,19] (.W 268435457 [3,5,7,43] (.B 468057643 (.W 536870913 [3,5,233] (.B 1073733343 (.W 1073741825 [3,5,19] .L) (.W 1073741825 [3,5,19] .L))) (.W 536870913 [3,5,233] .L)))) (.W 134217729 [3,5,7,11,13,19,6761] (.B 201325001 (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,233,251] .L)) (.W 268435457 [3,5,7,43,839,1223,4219] (.W 536870913 [3,5,7,17,19,31,47,103,233,251,2551,2749,5011] .L)))))) (.B 100663097 (.W 134217729 [3,7,11,13] (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,43,233,251] .L))) (.B 117014411 (.W 134217729 [3,7,19] (.W 268435457 [3,5,7] (.B 468057643 (.W 536870913 [3,5,7,233] .L) (.W 536870913 [3,5,7,233] .L)))) (.W 134217729 [3,5,7,11,13,19,107,6761] (.B 201325001 (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,233,251] .L)) (.W 268435457 [3,5,7,17,839,1223,4219] (.B 461911727 (.W 536870913 [3,5,233,251] .L) (.W 536870913 [3,5,7,17,19,31,47,103,233,251,2551,5011] .L)))))))))) (by decide +kernel)
private theorem p645 : G l507 l506 33554433 := B 41007103 (by decide) p643 p644
private theorem p646 : G l507 l506 16777217 := W [3,5,11,19,31,43,787,1571] (by decide +kernel) p645
private theorem p647 : G l502 l516 16777217 := L (.W 33554433 [3,5,11,19,31,43,787,1571] (.B 41007103 (.B 47868203 (.W 67108865 [3] (.B 76985287 (.W 134217729 [3,5,7,19,229] (.B 191472811 (.W 268435457 [3,43] (.W 536870913 [3,5,7,17,233,307] (.W 1073741825 [3,5] .L))) (.W 268435457 [3,43] (.W 536870913 [3,5,7,233,307] (.W 1073741825 [3,5,11] .L))))) (.W 134217729 [3,5,7,19,229] (.B 191472811 (.W 268435457 [3] (.W 536870913 [5,7,17,233,307] .L)) (.W 268435457 [3] (.W 536870913 [3,5,7,233,307] .L)))))) (.W 67108865 [3,5,11,13,47,1201,2707,7669] (.B 76985287 (.B 100663097 (.W 134217729 [3,5,7,11,229] (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,7,43,233,307] .L))) (.W 134217729 [3,5,7,11,13,19,41,229,6761] (.B 246042617 (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,7,233] .L)) (.W 268435457 [3,5,7,13,43,1223,4219] (.W 536870913 [3,5,7,31,47,103,233,307,2551,2749,5011] .L))))) (.B 100663097 (.W 134217729 [3,5,7,11,229] (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,43,233,307] .L))) (.W 134217729 [3,5,7,11,13,19,41,107,229,6761] (.B 246042617 (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,233] .L)) (.W 268435457 [3,5,7,13,17,1223,4219] (.B 461911727 (.W 536870913 [3,5,7,233,307] .L) (.W 536870913 [3,5,7,31,47,103,233,307,2551,5011] .L))))))))) (.B 47868203 (.W 67108865 [3] (.B 76985287 (.W 134217729 [3,7,19,229] (.B 191472811 (.W 268435457 [3,5,43] (.W 536870913 [3,5,7,17,233] .L)) (.W 268435457 [3,5,43] (.W 536870913 [3,5,7,233] .L)))) (.W 134217729 [3,7,19,229] (.B 191472811 (.W 268435457 [3,5] .L) (.W 268435457 [3,5] .L))))) (.W 67108865 [3,5,11,13,47,1201,2707,7669] (.B 76985287 (.B 100663097 (.W 134217729 [3,7,11,13,229] (.W 268435457 [3,5,7,43] (.W 536870913 [3,5,7,43,233,251] .L))) (.B 117014411 (.W 134217729 [3,7,19,229] (.W 268435457 [3,7,43] .L)) (.W 134217729 [3,5,7,11,13,19,41,229,6761] (.W 268435457 [3,5,7,13,43,839,1223,4219] (.W 536870913 [3,5,7,17,19,31,47,103,233,251,2551,2749,5011] .L))))) (.B 100663097 (.W 134217729 [3,7,11,13,229] (.W 268435457 [3,5,7] .L)) (.B 117014411 (.W 134217729 [3,7,19,229] (.W 268435457 [3,7] .L)) (.W 134217729 [3,5,7,11,13,19,41,107,229,6761] (.W 268435457 [3,5,7,13,17,839,1223,4219] .L))))))))) (by decide +kernel)
private theorem p648 : G l502 l506 16777217 := B 33554167 (by decide) p646 p647
private theorem p649 : G l502 l504 16777217 := B 30755327 (by decide) p635 p648
private theorem p650 : G l502 l498 16777217 := B 19502401 (by decide) p634 p649
private theorem p651 : G l502 l498 8388609 := W [3,5,7,11,31,1531] (by decide +kernel) p650
private theorem p652 : G l518 l517 16777217 := L (.B 33554167 (.W 33554433 [3,5,19,31,787,1571] (.W 67108865 [3,5,11,17,19,1201,7669] (.B 76985287 (.W 134217729 [3,5,7,17,6761] (.B 156019207 (.B 201325001 (.W 268435457 [3,7,43] (.W 536870913 [3,41,233] .L)) (.W 268435457 [3,5,7,29,43,1223] (.W 536870913 [3,5,7,41,47,103,233,2749] .L))) (.B 201325001 (.W 268435457 [3,7,43] (.W 536870913 [3,233] .L)) (.W 268435457 [3,5,7,29,43,1223] (.W 536870913 [3,5,7,11,47,103,233,2749] .L))))) (.W 134217729 [3,5,7,17,107,6761] (.B 156019207 (.B 201325001 (.W 268435457 [3,7] (.W 536870913 [3,7,41,233] .L)) (.W 268435457 [3,5,7,17,29,1223] (.B 461911727 (.W 536870913 [3,41,233] .L) (.W 536870913 [3,5,7,41,47,103,233] .L)))) (.B 201325001 (.W 268435457 [3,7] .L) (.W 268435457 [3,5,7,17,29,1223] (.B 461911727 .L (.W 536870913 [3,5,7,11,47,103,233] .L))))))))) (.W 33554433 [3,5,19,31,787,1571] (.W 67108865 [3,5,11,19,1201,2707,7669] (.B 76985287 (.W 134217729 [3,5,7,17,41,229,6761] (.B 156019207 (.W 268435457 [3,5,7,13,29,43,1223] .L) (.W 268435457 [3,5,7,13,29,43,1223] .L))) (.W 134217729 [3,5,7,17,41,107,229,6761] (.B 156019207 (.W 268435457 [3,5,7,13,17,29,1223] .L) (.W 268435457 [3,5,7,13,17,29,1223] .L))))))) (by decide +kernel)
private theorem p653 : G l520 l519 16777217 := L (.B 33554167 (.W 33554433 [3,5,31,1571] (.W 67108865 [3,5,11,17,47] (.B 76985287 (.B 123021307 (.W 134217729 [3,7,11] (.W 268435457 [3,5,7,43,239] (.W 536870913 [3,5,7,233] .L))) (.W 134217729 [3,7,11] (.W 268435457 [3,5,7,43] .L))) (.B 123021307 (.W 134217729 [3,7,11] (.W 268435457 [3,5,7,239] .L)) (.W 134217729 [3,7,11] (.W 268435457 [3,5,7] .L)))))) (.W 33554433 [3,5,31,1571] (.W 67108865 [3,5,11,47] (.B 76985287 (.B 123021307 (.W 134217729 [3,7,11,229] (.W 268435457 [3,5,7,43,239] .L)) (.W 134217729 [3,7,11,229] (.W 268435457 [3,5,7,43] .L))) (.B 123021307 (.W 134217729 [3,7,11,229] (.W 268435457 [3,5,7,239] .L)) (.W 134217729 [3,7,11,229] (.W 268435457 [3,5,7] .L))))))) (by decide +kernel)
private theorem p654 : G l522 l521 16777217 := L (.W 33554433 [3,5,11,19,31,43,787,1571] (.B 41007103 (.B 47868203 (.W 67108865 [3,5,17] (.B 76985287 (.W 134217729 [3,5,7] (.B 191472811 (.W 268435457 [3,5,7,43] (.W 536870913 [3,17,233,307] .L)) (.W 268435457 [3,5,7,43] (.W 536870913 [3,233,307] .L)))) (.W 134217729 [3,5,7] (.B 191472811 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L))))) (.W 67108865 [3,5,11,13,17,19,47,1201,7669] (.B 76985287 (.W 134217729 [3,5,7,11,13,17,6761] (.B 201325001 (.W 268435457 [3,5,7,43] .L) (.B 246042617 (.W 268435457 [3,5,7,43] .L) (.W 268435457 [3,5,7,29,43,1223,4219] .L)))) (.W 134217729 [3,5,7,11,13,17,107,6761] (.B 201325001 (.W 268435457 [3,5,7] .L) (.B 246042617 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7,17,29,1223,4219] .L))))))) (.B 47868203 (.W 67108865 [3,5,17] (.B 76985287 (.W 134217729 [3,7] (.B 191472811 (.W 268435457 [3,5,7,43] .L) (.W 268435457 [3,5,7,43] .L))) (.W 134217729 [3,7] (.B 191472811 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L))))) (.W 67108865 [3,5,11,13,17,19,47,1201,7669] (.B 76985287 (.B 117014411 (.W 134217729 [3,7] (.W 268435457 [3,5,7,43] .L)) (.W 134217729 [3,5,7,11,13,17,6761] (.B 201325001 (.W 268435457 [3,5,7,43] .L) (.W 268435457 [3,5,7,29,43,839,1223,4219] .L)))) (.B 117014411 (.W 134217729 [3,7] (.W 268435457 [3,5,7] .L)) (.W 134217729 [3,5,7,11,13,17,107,6761] (.B 201325001 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7,17,29,839,1223,4219] .L))))))))) (by decide +kernel)
private theorem p655 : G l501 l523 16777217 := L (.W 33554433 [3,5,11,19,31,43,787,1571] (.B 41007103 (.B 47868203 (.W 67108865 [3,5] (.B 76985287 (.W 134217729 [3,5,7,229] (.B 191472811 (.W 268435457 [3,7,43] .L) (.W 268435457 [3,7,43] .L))) (.W 134217729 [3,5,7,229] (.B 191472811 (.W 268435457 [3,7] .L) (.W 268435457 [3,7] .L))))) (.W 67108865 [3,5,11,13,19,47,1201,2707,7669] (.B 76985287 (.W 134217729 [3,5,7,11,13,17,41,229,6761] (.B 246042617 (.W 268435457 [3,5,7,43] .L) (.W 268435457 [3,5,7,13,29,43,1223,4219] .L))) (.W 134217729 [3,5,7,11,13,17,41,107,229,6761] (.B 246042617 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7,13,17,29,1223,4219] .L)))))) (.B 47868203 (.W 67108865 [3,5] (.B 76985287 (.W 134217729 [3,7,229] .L) (.W 134217729 [3,7,229] .L))) (.W 67108865 [3,5,11,13,19,47,1201,2707,7669] (.B 76985287 (.B 117014411 (.W 134217729 [3,7,229] .L) (.W 134217729 [3,5,7,11,13,17,41,229,6761] (.W 268435457 [3,5,7,13,29,43,839,1223,4219] .L))) (.B 117014411 (.W 134217729 [3,7,229] .L) (.W 134217729 [3,5,7,11,13,17,41,107,229,6761] .L))))))) (by decide +kernel)
private theorem p656 : G l501 l521 16777217 := B 33554167 (by decide) p654 p655
private theorem p657 : G l501 l519 16777217 := B 30755327 (by decide) p653 p656
private theorem p658 : G l501 l517 16777217 := B 19502401 (by decide) p652 p657
private theorem p659 : G l501 l517 8388609 := W [3,5,7,11,31,47,1531] (by decide +kernel) p658
private theorem p660 : G l501 l498 8388609 := B 16777183 (by decide) p651 p659
private theorem p661 : G l526 l524 16777217 := L (.B 33554167 (.W 33554433 [3,5,19,31,787] (.W 67108865 [3,11,17,29,61,1201,7669] (.B 100663097 (.W 134217729 [3,7] (.B 153970591 (.B 156019207 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L)) (.B 156019207 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L)))) (.W 134217729 [3,5,7,19,6761] (.B 153970591 (.B 156019207 (.B 201325001 (.W 268435457 [3,7] .L) (.W 268435457 [3,5,7,1223] .L)) (.B 201325001 (.W 268435457 [3,7] .L) (.W 268435457 [3,5,7,29,1223] .L))) (.B 156019207 (.B 201325001 (.W 268435457 [3,7] .L) (.W 268435457 [3,5,7,19,1223] .L)) (.B 201325001 (.W 268435457 [3,7] .L) (.W 268435457 [3,5,7,19,29,1223] .L)))))))) (.W 33554433 [3,5,19,31,787] (.W 67108865 [3,11,29,61,1201,2707,7669] (.B 100663097 (.W 134217729 [3,7,229] .L) (.W 134217729 [3,5,7,19,41,229,6761] .L))))) (by decide +kernel)
private theorem p662 : G l525 l527 16777217 := L (.B 30755327 (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,11,17,47,61] (.B 123021307 (.W 134217729 [3,7,11,19] (.B 153970591 (.W 268435457 [3,5,7,239] .L) (.W 268435457 [3,5,7,239] .L))) (.W 134217729 [3,7,11,19] .L)))) (.W 33554433 [3,5,31] (.W 67108865 [3,11,47,61] (.B 123021307 (.W 134217729 [3,7,11,19,229] .L) (.W 134217729 [3,7,11,19,229] .L))))) (.B 33554167 (.W 33554433 [3,5,11,19,31,43,787] (.B 41007103 (.B 47868203 (.W 67108865 [3,17,61] (.W 134217729 [3,5,7,19] .L)) (.W 67108865 [3,11,13,17,29,47,61,1201,7669] (.B 100663097 (.W 134217729 [3,5,7,11] (.B 153970591 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7] .L))) (.W 134217729 [3,5,7,11,13,19,6761] (.B 153970591 (.B 201325001 (.W 268435457 [3,5,7] .L) (.B 246042617 (.W 268435457 [3,5,7] .L) (.W 268435457 [3,5,7,1223,4219] .L))) (.B 201325001 .L (.B 246042617 .L (.W 268435457 [3,5,7,19,1223,4219] .L)))))))) (.B 47868203 (.W 67108865 [3,17,61] (.W 134217729 [3,7,19] .L)) (.W 67108865 [3,5,11,13,17,29,47,61,1201,7669] (.B 100663097 (.W 134217729 [3,7,11,13] .L) (.B 117014411 (.W 134217729 [3,7,19] .L) (.W 134217729 [3,5,7,11,13,19,6761] .L))))))) (.W 33554433 [3,5,11,19,31,43,787] (.B 41007103 (.B 47868203 (.W 67108865 [3,61] (.W 134217729 [3,5,7,19,229] .L)) (.W 67108865 [3,11,13,29,47,61,1201,2707,7669] (.B 100663097 (.W 134217729 [3,5,7,11,229] .L) (.W 134217729 [3,5,7,11,13,19,41,229,6761] .L)))) (.B 47868203 (.W 67108865 [3,61] (.W 134217729 [3,7,19,229] .L)) (.W 67108865 [3,5,11,13,29,47,61,1201,2707,7669] (.B 100663097 (.W 134217729 [3,7,11,13,229] .L) (.B 117014411 (.W 134217729 [3,7,19,229] .L) (.W 134217729 [3,5,7,11,13,19,41,229,6761] .L))))))))) (by decide +kernel)
private theorem p663 : G l525 l524 16777217 := B 19502401 (by decide) p661 p662
private theorem p664 : G l525 l524 8388609 := W [3,5,7,11,31,1531] (by decide +kernel) p663
private theorem p665 : G l500 l528 8388609 := L (.W 16777217 [3,5,7,11,31,47,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,19,31,787] (.W 67108865 [3,5,11,17,19,29,61,1201,7669] (.W 134217729 [3,5,7,17,6761] .L))) (.W 33554433 [3,5,19,31,787] (.W 67108865 [3,5,11,19,29,61,1201,2707,7669] (.W 134217729 [3,5,7,17,41,229,6761] .L)))) (.B 30755327 (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,5,11,17,47,61] (.B 123021307 (.W 134217729 [3,7,11] .L) (.W 134217729 [3,7,11] .L)))) (.W 33554433 [3,5,31] (.W 67108865 [3,5,11,47,61] (.B 123021307 (.W 134217729 [3,7,11,229] .L) (.W 134217729 [3,7,11,229] .L))))) (.B 33554167 (.W 33554433 [3,5,11,19,31,43,787] (.B 41007103 (.B 47868203 (.W 67108865 [3,5,17,61] (.W 134217729 [3,5,7] .L)) (.W 67108865 [3,5,11,13,17,19,29,47,61,1201,7669] (.W 134217729 [3,5,7,11,13,17,6761] .L))) (.B 47868203 (.W 67108865 [3,5,17,61] (.W 134217729 [3,7] .L)) (.W 67108865 [3,5,11,13,17,19,29,47,61,1201,7669] (.B 117014411 (.W 134217729 [3,7] .L) (.W 134217729 [3,5,7,11,13,17,6761] .L)))))) (.W 33554433 [3,5,11,19,31,43,787] (.B 41007103 (.B 47868203 (.W 67108865 [3,5,61] (.W 134217729 [3,5,7,229] .L)) (.W 67108865 [3,5,11,13,19,29,47,61,1201,2707,7669] (.W 134217729 [3,5,7,11,13,17,41,229,6761] .L))) (.B 47868203 (.W 67108865 [3,5,61] .L) (.W 67108865 [3,5,11,13,19,29,47,61,1201,2707,7669] (.B 117014411 .L (.W 134217729 [3,5,7,11,13,17,41,229,6761] .L)))))))))) (by decide +kernel)
private theorem p666 : G l500 l524 8388609 := B 16777183 (by decide) p664 p665
private theorem p667 : G l500 l498 8388609 := B 9623161 (by decide) p660 p666
private theorem p668 : G l500 l498 4194305 := W [3,5,7,13,23,47] (by decide +kernel) p667
private theorem p669 : G l499 l529 4194305 := L (.W 8388609 [3,5,7,13,23,47] (.B 16777183 (.W 16777217 [3,5,7,11,31,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,7,19,31,37,787] (.W 67108865 [3,11,17,47,1201,7669] .L)) (.W 33554433 [3,5,7,19,31,37,787] (.W 67108865 [3,11,47,1201,2707,7669] .L))) (.B 30755327 (.B 33554167 (.W 33554433 [3,5,31,37] (.W 67108865 [3,11,17,47] .L)) (.W 33554433 [3,5,31,37] (.W 67108865 [3,11,47] .L))) (.B 33554167 (.W 33554433 [3,5,7,11,19,31,37,43,787] (.B 41007103 (.B 47868203 (.W 67108865 [3,17] .L) (.W 67108865 [3,11,13,17,47,1201,7669] .L)) (.B 47868203 (.W 67108865 [3,17] .L) (.W 67108865 [3,5,11,13,17,47,1201,7669] .L)))) (.W 33554433 [3,5,7,11,19,31,37,43,787] (.B 41007103 (.B 47868203 (.W 67108865 [3] .L) (.W 67108865 [3,11,13,47,1201,2707,7669] .L)) (.B 47868203 (.W 67108865 [3] .L) (.W 67108865 [3,5,11,13,47,1201,2707,7669] .L)))))))) (.W 16777217 [3,5,7,11,31,47,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,7,19,31,37,787] (.W 67108865 [3,5,11,17,19,47,1201,7669] .L)) (.W 33554433 [3,5,7,19,31,37,787] (.W 67108865 [3,5,11,19,47,1201,2707,7669] .L))) (.B 30755327 (.B 33554167 (.W 33554433 [3,5,31,37] (.W 67108865 [3,5,11,17,47] .L)) (.W 33554433 [3,5,31,37] (.W 67108865 [3,5,11,47] .L))) (.B 33554167 (.W 33554433 [3,5,7,11,19,31,37,43,787] (.B 41007103 (.B 47868203 (.W 67108865 [3,5,17] .L) (.W 67108865 [3,5,11,13,17,19,47,1201,7669] .L)) (.B 47868203 (.W 67108865 [3,5,17] .L) (.W 67108865 [3,5,11,13,17,19,47,1201,7669] .L)))) (.W 33554433 [3,5,7,11,19,31,37,43,787] (.B 41007103 (.B 47868203 (.W 67108865 [3,5] .L) (.W 67108865 [3,5,11,13,19,47,1201,2707,7669] .L)) (.B 47868203 .L (.W 67108865 [3,5,11,13,19,47,1201,2707,7669] .L)))))))))) (by decide +kernel)
private theorem p670 : G l499 l498 4194305 := B 4811581 (by decide) p668 p669
private theorem p671 : G l499 l498 2097153 := W [3,5,7,13,61,113] (by decide +kernel) p670
private theorem p672 : G l532 l530 8388609 := L (.B 16777183 (.W 16777217 [3,5,7,11,31,71,1531] (.B 19502401 (.W 33554433 [3,5,19,31,233,787,1571] (.B 67108351 (.W 67108865 [3,5,11,1201,7669] .L) (.W 67108865 [3,5,11,97,1201,7669] .L))) (.B 30755327 (.W 33554433 [3,5,31,1571] (.B 67108351 (.W 67108865 [3,11,47] .L) (.W 67108865 [3,11,47] .L))) (.W 33554433 [3,5,11,19,31,43,233,787,1571] (.B 41007103 (.B 47868203 (.B 67108351 (.W 67108865 [3] .L) (.W 67108865 [3] .L)) (.B 67108351 (.W 67108865 [3,5,11,13,47,1201,7669] .L) (.W 67108865 [3,5,11,13,47,97,1201,7669] .L))) (.B 47868203 (.B 67108351 (.W 67108865 [3] .L) (.W 67108865 [3] .L)) (.B 67108351 (.W 67108865 [3,5,11,13,47,1201,7669] .L) (.W 67108865 [3,5,11,13,47,97,1201,7669] .L)))))))) (.W 16777217 [3,5,7,11,31,47,71,1531] (.B 19502401 (.W 33554433 [3,5,19,31,233,787,1571] (.B 67108351 (.W 67108865 [3,5,11,19,1201,7669] .L) (.W 67108865 [3,5,11,19,97,1201,7669] .L))) (.B 30755327 (.W 33554433 [3,5,31,1571] (.B 67108351 (.W 67108865 [3,5,11,47] .L) (.W 67108865 [3,5,11,47] .L))) (.W 33554433 [3,5,11,19,31,43,233,787,1571] (.B 41007103 (.B 47868203 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5,11,13,19,47,1201,7669] .L) (.W 67108865 [3,5,11,13,19,47,97,1201,7669] .L))) (.B 47868203 (.B 67108351 (.W 67108865 [3,5] .L) (.W 67108865 [3,5] .L)) (.B 67108351 (.W 67108865 [3,5,11,13,19,47,1201,7669] .L) (.W 67108865 [3,5,11,13,19,47,97,1201,7669] .L))))))))) (by decide +kernel)
private theorem p673 : G l531 l533 8388609 := L (.B 16777183 (.W 16777217 [3,5,7,11,31,71,1531] (.B 19502401 (.W 33554433 [3,5,19,31,233,787] (.B 67108351 (.W 67108865 [3,11,29,61,1201,7669] .L) (.W 67108865 [3,11,29,61,97,1201,7669] .L))) (.B 30755327 (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,11,47,61] .L) (.W 67108865 [3,11,47,61] .L))) (.W 33554433 [3,5,11,19,31,43,233,787] (.B 41007103 (.B 47868203 (.B 67108351 (.W 67108865 [3,61] .L) (.W 67108865 [3,61] .L)) (.B 67108351 (.W 67108865 [3,11,13,29,47,61,1201,7669] .L) (.W 67108865 [3,11,13,29,47,61,97,1201,7669] .L))) (.B 47868203 (.B 67108351 (.W 67108865 [3,61] .L) (.W 67108865 [3,61] .L)) (.B 67108351 (.W 67108865 [3,5,11,13,29,47,61,1201,7669] .L) (.W 67108865 [3,5,11,13,29,47,61,97,1201,7669] .L)))))))) (.W 16777217 [3,5,7,11,31,47,71,1531] (.B 19502401 (.W 33554433 [3,5,19,31,233,787] (.B 67108351 (.W 67108865 [3,5,11,19,29,61,1201,7669] .L) (.W 67108865 [3,5,11,19,29,61,97,1201,7669] .L))) (.B 30755327 (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,11,47,61] .L) (.W 67108865 [3,5,11,47,61] .L))) (.W 33554433 [3,5,11,19,31,43,233,787] (.B 41007103 (.B 47868203 .L (.B 67108351 (.W 67108865 [3,5,11,13,19,29,47,61,1201,7669] .L) (.W 67108865 [3,5,11,13,19,29,47,61,97,1201,7669] .L))) (.B 47868203 .L (.B 67108351 (.W 67108865 [3,5,11,13,19,29,47,61,1201,7669] .L) (.W 67108865 [3,5,11,13,19,29,47,61,97,1201,7669] .L))))))))) (by decide +kernel)
private theorem p674 : G l531 l530 8388609 := B 9623161 (by decide) p672 p673
private theorem p675 : G l531 l530 4194305 := W [3,5,7,13,23,47,1873] (by decide +kernel) p674
private theorem p676 : G l410 l534 4194305 := L (.W 8388609 [3,5,7,13,23,47,1873] (.B 16777183 (.W 16777217 [3,5,7,11,31,71,1531] (.B 19502401 (.W 33554433 [3,5,7,19,31,37,233,787] .L) (.B 30755327 (.W 33554433 [3,5,31,37] .L) (.W 33554433 [3,5,7,11,19,31,37,43,233,787] .L)))) (.W 16777217 [3,5,7,11,31,47,71,1531] (.B 19502401 (.W 33554433 [3,5,7,19,31,37,233,787] .L) (.B 30755327 (.W 33554433 [3,5,31,37] .L) (.W 33554433 [3,5,7,11,19,31,37,43,233,787] .L)))))) (by decide +kernel)
private theorem p677 : G l410 l530 4194305 := B 4811581 (by decide) p675 p676
private theorem p678 : G l410 l530 2097153 := W [3,5,7,11,13,61,113] (by decide +kernel) p677
private theorem p679 : G l410 l498 2097153 := B 4194271 (by decide) p671 p678
private theorem p680 : G l410 l480 2097153 := B 3145721 (by decide) p633 p679
private theorem p681 : G l410 l409 2097153 := B 2562943 (by decide) p609 p680
private theorem p682 : G l537 l535 2097153 := L (.B 4194271 (.W 4194305 [3,7] (.W 8388609 [3,5,7,47] (.B 9623167 (.W 16777217 [3,5,19,1531] (.B 33554167 (.W 33554433 [3,5,31,1259,2357] (.W 67108865 [3,5,11,17,47] (.W 134217729 [3,5,7,11] (.B 201326143 (.W 268435457 [3,5,7] (.W 536870913 [3,5,13,29,233] (.B 1073733343 (.W 1073741825 [3,19] .L) (.W 1073741825 [3,19] .L)))) (.W 268435457 [3,5,7] (.W 536870913 [3,5,13,29,233] (.B 1073733343 (.W 1073741825 [3,5,19] .L) (.W 1073741825 [3,5,19] .L)))))))) (.W 33554433 [3,5,31,1259,2357] (.W 67108865 [3,5,11,47] (.W 134217729 [3,5,7,11,229] (.B 201326143 (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,13,29,233] .L)) (.W 268435457 [3,5,7] (.W 536870913 [3,5,7,13,29,233] .L)))))))) (.W 16777217 [3,5,19,1531] (.B 33554167 (.W 33554433 [3,5,31,2357] (.W 67108865 [3,5,7,11,17,47] (.W 134217729 [3,5,7,11] .L))) (.W 33554433 [3,5,31,2357] (.W 67108865 [3,5,7,11,47] (.W 134217729 [3,5,7,11,229] .L)))))))) (.W 4194305 [3,7] (.W 8388609 [3,5,7,47] (.B 9623167 (.W 16777217 [3,5,19,71,1531] (.W 33554433 [3,5,31,1259,2357] (.B 67108351 (.W 67108865 [3,5,11,47] .L) (.W 67108865 [3,5,11,47] .L)))) (.W 16777217 [3,5,19,71,1531] (.W 33554433 [3,5,31,2357] (.B 67108351 (.W 67108865 [3,5,7,11,47] .L) (.W 67108865 [3,5,7,11,47] .L)))))))) (by decide +kernel)
private theorem p683 : G l539 l538 2097153 := L (.W 4194305 [3,5,7,13,61,67,113] (.W 8388609 [3,5,7,13,23,47] (.B 9623167 (.B 15377657 (.B 16777183 (.W 16777217 [3,5,1531] (.B 33554167 (.W 33554433 [3,5,31,1259] (.W 67108865 [3,11,17,47,59] (.W 134217729 [3,5,7,11,19] .L))) (.W 33554433 [3,5,31,1259] (.W 67108865 [3,11,47,59] .L)))) (.W 16777217 [3,5,1531] (.B 33554167 (.W 33554433 [3,5,31,1259] (.W 67108865 [3,5,11,17,47,59] .L)) (.W 33554433 [3,5,31,1259] (.W 67108865 [3,5,11,47,59] .L))))) (.B 16777183 (.W 16777217 [3,5,11,31,1531] (.B 33554167 (.W 33554433 [3,5,11,19,31,43,787,1259,2357] (.B 47868203 (.W 67108865 [3,17] .L) (.W 67108865 [3,7,11,13,17,47,61,1201,7669] .L))) (.W 33554433 [3,5,11,19,31,43,787,1259,2357] (.B 47868203 (.W 67108865 [3] .L) (.W 67108865 [3,7,11,13,47,61,1201,2707,7669] .L))))) (.W 16777217 [3,5,11,31,47,1531] (.B 33554167 (.W 33554433 [3,5,11,19,31,43,787,1259,2357] (.B 47868203 (.W 67108865 [3,5,17] .L) (.W 67108865 [3,5,7,11,13,17,19,47,61,1201,7669] .L))) (.W 33554433 [3,5,11,19,31,43,787,1259,2357] (.B 47868203 (.W 67108865 [3,5] .L) (.W 67108865 [3,5,7,11,13,19,47,61,1201,2707,7669] .L))))))) (.B 15377657 (.B 16777183 (.W 16777217 [3,5,1531] (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,7,11,17,47,59] .L)) (.W 33554433 [3,5,31] (.W 67108865 [3,7,11,47,59] .L)))) (.W 16777217 [3,5,1531] (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,5,7,11,17,47,59] .L)) (.W 33554433 [3,5,31] (.W 67108865 [3,5,7,11,47,59] .L))))) (.B 16777183 (.W 16777217 [3,5,11,17,31,1531] (.B 33554167 (.W 33554433 [3,5,11,13,19,31,43,787,2357] (.B 47868203 (.W 67108865 [3,7,17] .L) (.W 67108865 [3,7,11,13,17,47,1201,2671,7669] .L))) (.W 33554433 [3,5,11,13,19,31,43,787,2357] (.B 47868203 (.W 67108865 [3,7] .L) (.W 67108865 [3,7,11,13,47,1201,2671,2707,7669] .L))))) (.W 16777217 [3,5,11,17,31,47,1531] (.B 33554167 (.W 33554433 [3,5,11,13,19,31,43,787,2357] (.B 47868203 .L (.W 67108865 [3,5,7,11,13,17,19,47,1201,2671,7669] .L))) (.W 33554433 [3,5,11,13,19,31,43,787,2357] (.B 47868203 .L (.W 67108865 [3,5,7,11,13,19,47,1201,2671,2707,7669] .L)))))))))) (by decide +kernel)
private theorem p684 : G l536 l540 2097153 := L (.W 4194305 [3,5,7,11,13,61,67,113] (.W 8388609 [3,5,7,13,23,47,1873] (.B 9623167 (.B 15377657 (.B 16777183 (.W 16777217 [3,5,71,1531] (.W 33554433 [3,5,31,1259] .L)) (.W 16777217 [3,5,71,1531] (.W 33554433 [3,5,31,1259] .L))) (.B 16777183 (.W 16777217 [3,5,11,31,71,1531] (.W 33554433 [3,5,11,19,31,43,233,787,1259,2357] .L)) (.W 16777217 [3,5,11,31,47,71,1531] (.W 33554433 [3,5,11,19,31,43,233,787,1259,2357] .L)))) (.B 15377657 (.B 16777183 (.W 16777217 [3,5,71,1531] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,5,71,1531] (.W 33554433 [3,5,31] .L))) (.B 16777183 (.W 16777217 [3,5,11,17,31,71,1531] (.W 33554433 [3,5,11,13,19,31,43,233,787,2357] .L)) (.W 16777217 [3,5,11,17,31,47,71,1531] (.W 33554433 [3,5,11,13,19,31,43,233,787,2357] .L))))))) (by decide +kernel)
private theorem p685 : G l536 l538 2097153 := B 4194271 (by decide) p683 p684
private theorem p686 : G l536 l535 2097153 := B 3145721 (by decide) p682 p685
private theorem p687 : G l542 l541 2097153 := L (.B 4194271 (.W 4194305 [3,7] (.W 8388609 [3,7,47] (.B 9623167 (.W 16777217 [3,5,19,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,31,1259] (.W 67108865 [3,5,11,17] .L)) (.W 33554433 [3,31,1259] (.W 67108865 [3,5,11] .L))) (.B 33554167 (.W 33554433 [3,5,31,1259] (.B 41007103 (.W 67108865 [3,5,11,17,47] .L) (.W 67108865 [3,5,11,17,47] .L))) (.W 33554433 [3,5,31,1259] (.B 41007103 (.W 67108865 [3,5,11,47] .L) (.W 67108865 [3,5,11,47] .L)))))) (.W 16777217 [3,5,19,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,31] .L) (.W 33554433 [3,31] .L)) (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L))))))) (.W 4194305 [3,7] (.W 8388609 [3,7,47] (.B 9623167 (.W 16777217 [3,5,19,71,1531] (.B 19502401 (.W 33554433 [3,31,1259] .L) (.W 33554433 [3,5,31,1259] .L))) (.W 16777217 [3,5,19,71,1531] (.B 19502401 (.W 33554433 [3,31] .L) (.W 33554433 [3,5,31] .L))))))) (by decide +kernel)
private theorem p688 : G l341 l543 2097153 := L (.B 4194271 (.W 4194305 [3,5,7,13,61,67,113] (.W 8388609 [3,5,7,13,23,47] (.B 9623167 (.B 16777183 (.W 16777217 [3,5,7,11,31,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,19,31,787,1259] .L) (.W 33554433 [3,5,19,31,787,1259] .L)) (.B 30755327 (.B 33554167 (.W 33554433 [3,5,31,1259] .L) (.W 33554433 [3,5,31,1259] .L)) (.B 33554167 (.W 33554433 [3,5,11,19,31,43,787,1259] .L) (.W 33554433 [3,5,11,19,31,43,787,1259] .L))))) (.W 16777217 [3,5,7,11,31,47,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,19,31,787,1259] .L) (.W 33554433 [3,5,19,31,787,1259] .L)) (.B 30755327 (.B 33554167 (.W 33554433 [3,5,31,1259] .L) (.W 33554433 [3,5,31,1259] .L)) (.B 33554167 (.W 33554433 [3,5,11,19,31,43,787,1259] .L) (.W 33554433 [3,5,11,19,31,43,787,1259] .L)))))) (.B 16777183 (.W 16777217 [3,5,7,11,17,31,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,13,19,31,787] .L) (.W 33554433 [3,5,13,19,31,787] .L)) (.B 30755327 (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L)) (.B 33554167 (.W 33554433 [3,5,11,13,19,31,43,787] .L) (.W 33554433 [3,5,11,13,19,31,43,787] .L))))) (.W 16777217 [3,5,7,11,17,31,47,1531] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,13,19,31,787] .L) (.W 33554433 [3,5,13,19,31,787] .L)) (.B 30755327 (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L)) (.B 33554167 (.W 33554433 [3,5,11,13,19,31,43,787] .L) (.W 33554433 [3,5,11,13,19,31,43,787] .L))))))))) (.W 4194305 [3,5,7,11,13,61,67,113] (.W 8388609 [3,5,7,13,23,47,1873] (.B 9623167 (.B 16777183 (.W 16777217 [3,5,7,11,31,71,1531] (.B 19502401 (.W 33554433 [3,5,19,31,233,787,1259] .L) (.B 30755327 (.W 33554433 [3,5,31,1259] .L) (.W 33554433 [3,5,11,19,31,43,233,787,1259] .L)))) (.W 16777217 [3,5,7,11,31,47,71,1531] (.B 19502401 (.W 33554433 [3,5,19,31,233,787,1259] .L) (.B 30755327 .L (.W 33554433 [3,5,11,19,31,43,233,787,1259] .L))))) (.B 16777183 (.W 16777217 [3,5,7,11,17,31,71,1531] (.B 19502401 .L (.B 30755327 .L (.W 33554433 [3,5,11,13,19,31,43,233,787] .L)))) (.W 16777217 [3,5,7,11,17,31,47,71,1531] .L)))))) (by decide +kernel)
private theorem p689 : G l341 l541 2097153 := B 3145721 (by decide) p687 p688
private theorem p690 : G l341 l535 2097153 := B 2562943 (by decide) p686 p689
private theorem p691 : G l341 l409 2097153 := B 2405791 (by decide) p681 p690
private theorem p692 : G l341 l409 1048577 := W [3,7,23,59,71,1109] (by decide +kernel) p691
private theorem p693 : G l341 l409 524289 := W [3,5,7,13] (by decide +kernel) p692
private theorem p694 : G l341 l379 524289 := B 1048573 (by decide) p517 p693
private theorem p695 : G l341 l340 524289 := B 1048447 (by decide) p479 p694
private theorem p696 : G l341 l340 262145 := W [3] (by decide +kernel) p695
private theorem p697 : G l549 l544 2097153 := L (.W 4194305 [3,5,7,13,113] (.B 4811581 (.W 8388609 [3,5,7,47] (.B 9623161 (.B 12581357 (.W 16777217 [3,5] (.B 33554167 (.W 33554433 [3,31,1571,2357] (.W 67108865 [3,17,47,61] (.B 76985287 (.W 134217729 [3,5,7] (.W 268435457 [3,5,13,43] .L)) (.W 134217729 [3,5,7] .L)))) (.W 33554433 [3,31,1571,2357] (.W 67108865 [3,47,61] (.B 76985287 (.W 134217729 [3,5,7,229] .L) (.W 134217729 [3,5,7,229] .L)))))) (.B 15377657 (.W 16777217 [3,5,7] (.B 33554167 (.W 33554433 [3,31,1571] (.W 67108865 [3,5,17,47,59] (.B 76985287 (.W 134217729 [3,7] .L) (.W 134217729 [3,7] .L)))) (.W 33554433 [3,31,1571] (.W 67108865 [3,5,47,59] (.B 76985287 (.W 134217729 [3,7,229] .L) (.W 134217729 [3,7,229] .L)))))) (.W 16777217 [3,5,7,11,31] (.B 33554167 (.W 33554433 [3,5,11,19,31,1571,2357] (.W 67108865 [3,5,7,13,17,47,7669] (.B 76985287 (.W 134217729 [3,5,7,17,37] .L) (.W 134217729 [3,5,7,17,37,107] .L)))) (.W 33554433 [3,5,11,19,31,1571,2357] (.W 67108865 [3,5,7,13,47,2707,7669] (.B 76985287 (.W 134217729 [3,5,7,17,37,41,229] .L) (.W 134217729 [3,5,7,17,37,41,107,229] .L)))))))) (.B 12581357 (.W 16777217 [3,5] (.B 33554167 (.W 33554433 [3,31,2357] (.W 67108865 [3,17,47,61] .L)) (.W 33554433 [3,31,2357] (.W 67108865 [3,47,61] .L)))) (.B 15377657 (.W 16777217 [3,5,7] (.B 33554167 (.W 33554433 [3,31] (.W 67108865 [3,5,17,47,59,61] .L)) (.W 33554433 [3,31] (.W 67108865 [3,5,47,59,61] .L)))) (.W 16777217 [3,5,7,11,31] (.B 33554167 (.W 33554433 [3,5,11,19,31,2357] (.W 67108865 [3,5,7,13,17,29,47,61,7669] .L)) (.W 33554433 [3,5,11,19,31,2357] (.W 67108865 [3,5,7,13,29,47,61,2707,7669] .L)))))))) (.W 8388609 [3,5,7,47] (.B 12581357 (.W 16777217 [3,5] (.B 33554167 (.W 33554433 [3,31,37,2357] .L) (.W 33554433 [3,31,37,2357] .L))) (.B 15377657 (.W 16777217 [3,5,7] (.B 33554167 (.W 33554433 [3,31,37] .L) (.W 33554433 [3,31,37] .L))) (.W 16777217 [3,5,7,11,31] (.B 33554167 (.W 33554433 [3,5,7,11,19,31,37,2357] .L) (.W 33554433 [3,5,7,11,19,31,37,2357] .L)))))))) (by decide +kernel)
private theorem p698 : G l548 l550 2097153 := L (.W 4194305 [3,5,7,11,13,113] (.B 4811581 (.W 8388609 [3,5,47,1873] (.B 9623161 (.B 12581357 (.W 16777217 [3,5,71] (.W 33554433 [3,31,1571,2357] (.B 67108351 (.W 67108865 [3,47,61] .L) (.W 67108865 [3,47,61] .L)))) (.B 15377657 (.W 16777217 [3,5,7,71] (.W 33554433 [3,31,1571] (.B 67108351 (.W 67108865 [3,5,47,59] .L) (.W 67108865 [3,5,47,59] .L)))) (.W 16777217 [3,5,7,11,31,71] (.W 33554433 [3,5,11,19,31,233,1571,2357] (.B 67108351 (.W 67108865 [3,5,7,13,47,7669] .L) (.W 67108865 [3,5,7,13,47,97,7669] .L)))))) (.B 12581357 (.W 16777217 [3,5,71] (.W 33554433 [3,31,2357] .L)) (.B 15377657 (.W 16777217 [3,5,7,71] (.W 33554433 [3,31] .L)) (.W 16777217 [3,5,7,11,31,71] (.W 33554433 [3,5,11,19,31,233,2357] .L)))))) (.W 8388609 [3,5,47,1873] (.B 12581357 (.W 16777217 [3,5,71] (.W 33554433 [3,31,37,2357] .L)) (.B 15377657 (.W 16777217 [3,5,7,71] (.W 33554433 [3,31,37] .L)) (.W 16777217 [3,5,7,11,31,71] (.W 33554433 [3,5,7,11,19,31,37,233,2357] .L))))))) (by decide +kernel)
private theorem p699 : G l548 l544 2097153 := B 4194271 (by decide) p697 p698
private theorem p700 : G l547 l551 2097153 := L (.B 4194271 (.W 4194305 [3,5,7,13,113] (.B 4811581 (.W 8388609 [3,5,7,23,47] (.B 9623161 (.B 12581357 (.W 16777217 [3,5] (.B 19502401 (.B 33554167 (.W 33554433 [3,31,1571] .L) (.W 33554433 [3,31,1571] .L)) (.B 33554167 (.W 33554433 [3,31,1571] .L) (.W 33554433 [3,31,1571] .L)))) (.W 16777217 [3,5,7,11,31] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,19,31,1571] .L) (.W 33554433 [3,5,19,31,1571] .L)) (.B 30755327 (.B 33554167 (.W 33554433 [3,31,1571] .L) (.W 33554433 [3,31,1571] .L)) (.B 33554167 (.W 33554433 [3,5,11,19,31,1571] .L) (.W 33554433 [3,5,11,19,31,1571] .L)))))) (.B 12581357 (.W 16777217 [3,5] (.B 19502401 (.B 33554167 (.W 33554433 [3,31] .L) (.W 33554433 [3,31] .L)) (.B 33554167 (.W 33554433 [3,31] .L) (.W 33554433 [3,31] .L)))) (.W 16777217 [3,5,7,11,31] (.B 19502401 (.B 33554167 (.W 33554433 [3,5,19,31] .L) (.W 33554433 [3,5,19,31] .L)) (.B 30755327 (.B 33554167 (.W 33554433 [3,31] .L) (.W 33554433 [3,31] .L)) (.B 33554167 (.W 33554433 [3,5,11,19,31] .L) (.W 33554433 [3,5,11,19,31] .L)))))))) (.W 8388609 [3,5,7,23,47] (.B 12581357 (.W 16777217 [3,5] .L) (.W 16777217 [3,5,7,11,31] (.B 19502401 .L (.B 30755327 .L (.B 33554167 (.W 33554433 [3,5,7,11,19,31,37] .L) (.W 33554433 [3,5,7,11,19,31,37] .L))))))))) (.W 4194305 [3,5,7,11,13,113] (.B 4811581 (.W 8388609 [3,5,23,47,1873] (.B 9623161 (.B 12581357 (.W 16777217 [3,5,71] (.B 19502401 .L (.W 33554433 [3,31,1571] .L))) (.W 16777217 [3,5,7,11,31,71] (.B 19502401 (.W 33554433 [3,5,19,31,233,1571] .L) (.B 30755327 (.W 33554433 [3,31,1571] .L) (.W 33554433 [3,5,11,19,31,233,1571] .L))))) (.B 12581357 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,7,11,31,71] .L)))) (.W 8388609 [3,5,23,47,1873] (.B 12581357 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,7,11,31,71] .L)))))) (by decide +kernel)
private theorem p701 : G l547 l544 2097153 := B 2562943 (by decide) p699 p700
private theorem p702 : G l546 l552 2097153 := L (.B 2562943 (.B 4194271 (.W 4194305 [3,5,7,13,67,113] (.W 8388609 [3,5,7,47] (.B 9623167 (.B 12581357 (.W 16777217 [3,5] (.B 33554167 (.W 33554433 [3,31,1259,2357] .L) (.W 33554433 [3,31,1259,2357] .L))) (.B 15377657 (.W 16777217 [3,5,7] (.B 33554167 (.W 33554433 [3,31,1259] .L) (.W 33554433 [3,31,1259] .L))) (.W 16777217 [3,5,7,11,31] (.B 33554167 (.W 33554433 [3,5,11,19,31,1259,2357] .L) (.W 33554433 [3,5,11,19,31,1259,2357] .L))))) (.B 12581357 (.W 16777217 [3,5] .L) (.B 15377657 (.W 16777217 [3,5,7] .L) (.W 16777217 [3,5,7,11,17,31] (.B 33554167 (.W 33554433 [3,5,11,13,19,31,2357] .L) (.W 33554433 [3,5,11,13,19,31,2357] .L)))))))) (.W 4194305 [3,5,7,11,13,67,113] (.W 8388609 [3,5,47,1873] (.B 9623167 (.B 12581357 (.W 16777217 [3,5,71] .L) (.B 15377657 (.W 16777217 [3,5,7,71] .L) (.W 16777217 [3,5,7,11,31,71] .L))) (.B 12581357 (.W 16777217 [3,5,71] .L) (.B 15377657 (.W 16777217 [3,5,7,71] .L) (.W 16777217 [3,5,7,11,17,31,71] .L))))))) (.B 4194271 (.W 4194305 [3,5,7,13,67,113] (.W 8388609 [3,5,7,23,47] (.B 9623167 (.B 12581357 (.W 16777217 [3,5] .L) (.W 16777217 [3,5,7,11,31] .L)) (.B 12581357 (.W 16777217 [3,5] .L) (.W 16777217 [3,5,7,11,17,31] .L))))) (.W 4194305 [3,5,7,11,13,67,113] (.W 8388609 [3,5,23,47,1873] (.B 9623167 (.B 12581357 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,7,11,31,71] .L)) (.B 12581357 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,7,11,17,31,71] .L))))))) (by decide +kernel)
private theorem p703 : G l546 l544 2097153 := B 2405791 (by decide) p701 p702
private theorem p704 : G l546 l544 1048577 := W [3,7,59,71,1109] (by decide +kernel) p703
private theorem p705 : G l555 l553 2097153 := L (.B 4194271 (.W 4194305 [3,7,13,113] (.B 4811581 (.B 6290681 (.W 8388609 [3,5,7,47] (.B 9623161 (.W 16777217 [3,5] (.B 33554167 (.W 33554433 [3,31,227,1571,2357] .L) (.W 33554433 [3,31,227,1571,2357] .L))) (.W 16777217 [3,5] (.B 33554167 (.W 33554433 [3,31,227,2357] .L) (.W 33554433 [3,31,227,2357] .L))))) (.W 8388609 [3,5,7,47] (.B 9623161 (.B 15377657 (.W 16777217 [3,5] (.B 33554167 (.W 33554433 [3,29,31,1571] .L) (.W 33554433 [3,29,31,1571] .L))) (.W 16777217 [3,5,11,19,31] (.B 33554167 (.W 33554433 [3,5,11,19,29,31,113,1571,2357] .L) (.W 33554433 [3,5,11,19,29,31,113,1571,2357] .L)))) (.B 15377657 (.W 16777217 [3,5] (.B 33554167 (.W 33554433 [3,29,31] .L) (.W 33554433 [3,29,31] .L))) (.W 16777217 [3,5,11,19,31] (.B 33554167 (.W 33554433 [3,5,11,19,29,31,113,2357] .L) (.W 33554433 [3,5,11,19,29,31,113,2357] .L))))))) (.B 6290681 (.W 8388609 [3,5,7,47] (.W 16777217 [3,5] .L)) (.W 8388609 [3,5,7,47] (.B 15377657 (.W 16777217 [3,5] .L) (.W 16777217 [3,5,11,19,31] .L)))))) (.W 4194305 [3,7,11,13,113] (.B 4811581 (.B 6290681 (.W 8388609 [3,5,47] (.B 9623161 (.W 16777217 [3,5,71] (.W 33554433 [3,31,227,1571,2357] .L)) (.W 16777217 [3,5,71] .L))) (.W 8388609 [3,5,47,1873] (.B 9623161 (.B 15377657 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,11,19,31,71] (.W 33554433 [3,5,11,19,29,31,113,233,1571,2357] .L))) (.B 15377657 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,11,19,31,71] .L))))) (.B 6290681 (.W 8388609 [3,5,47] (.W 16777217 [3,5,71] .L)) (.W 8388609 [3,5,47,1873] (.B 15377657 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,11,19,31,71] .L))))))) (by decide +kernel)
private theorem p706 : G l554 l556 2097153 := L (.B 4194271 (.W 4194305 [3,5,7,13,113] (.B 4811581 (.B 6290681 (.W 8388609 [3,7,47] (.B 9623161 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L))) (.W 8388609 [3,5,7,23,47] (.B 9623161 (.W 16777217 [3,5,7,11,19,31] .L) (.W 16777217 [3,5,7,11,19,31] .L)))) (.B 6290681 (.W 8388609 [3,7,47] (.W 16777217 [3,5] .L)) (.W 8388609 [3,5,7,23,47] (.W 16777217 [3,5,7,11,19,31] .L))))) (.W 4194305 [3,5,7,11,13,113] (.B 4811581 (.B 6290681 (.W 8388609 [3,47] (.B 9623161 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,71] .L))) (.W 8388609 [3,5,23,47,1873] (.B 9623161 (.W 16777217 [3,5,7,11,19,31,71] .L) (.W 16777217 [3,5,7,11,19,31,71] .L)))) (.B 6290681 (.W 8388609 [3,47] (.W 16777217 [3,5,71] .L)) (.W 8388609 [3,5,23,47,1873] (.W 16777217 [3,5,7,11,19,31,71] .L)))))) (by decide +kernel)
private theorem p707 : G l554 l553 2097153 := B 2562943 (by decide) p705 p706
private theorem p708 : G l545 l557 2097153 := L (.B 2562943 (.B 4194271 (.W 4194305 [3,7,13,67,113] (.B 6290681 (.W 8388609 [3,5,7,47] (.B 9623167 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L))) (.W 8388609 [3,5,7,47] (.B 9623167 (.B 15377657 (.W 16777217 [3,5] .L) (.W 16777217 [3,5,11,19,31] .L)) (.B 15377657 (.W 16777217 [3,5] .L) (.W 16777217 [3,5,11,17,19,31] .L)))))) (.W 4194305 [3,7,11,13,67,113] (.B 6290681 (.W 8388609 [3,5,47] (.B 9623167 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,71] .L))) (.W 8388609 [3,5,47,1873] (.B 9623167 (.B 15377657 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,11,19,31,71] .L)) (.B 15377657 (.W 16777217 [3,5,71] .L) (.W 16777217 [3,5,11,17,19,31,71] .L))))))) (.B 4194271 (.W 4194305 [3,5,7,13,67,113] (.B 6290681 (.W 8388609 [3,7,47] (.B 9623167 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L))) (.W 8388609 [3,5,7,23,47] (.B 9623167 (.W 16777217 [3,5,7,11,19,31] .L) (.W 16777217 [3,5,7,11,17,19,31] .L))))) (.W 4194305 [3,5,7,11,13,67,113] (.B 6290681 (.W 8388609 [3,47] .L) (.W 8388609 [3,5,23,47,1873] .L))))) (by decide +kernel)
private theorem p709 : G l545 l553 2097153 := B 2405791 (by decide) p707 p708
private theorem p710 : G l545 l553 1048577 := W [3,7,59,71,1109] (by decide +kernel) p709
private theorem p711 : G l545 l544 1048577 := B 2096893 (by decide) p704 p710
private theorem p712 : G l545 l544 524289 := W [3,5,7,13] (by decide +kernel) p711
private theorem p713 : G l336 l558 524289 := L (.W 1048577 [3,5,7,13] (.W 2097153 [3,7,23,59,71,1109] (.B 2405791 (.B 2562943 (.B 4194271 (.W 4194305 [3,7,13,61,113] (.B 4811581 (.W 8388609 [3,5,7,13,47] (.B 9623161 (.B 15377657 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,11,31,1531] .L)) (.B 15377657 .L (.W 16777217 [3,5,11,31,1531] .L)))) (.W 8388609 [3,5,7,13,47] .L))) (.W 4194305 [3,7,11,13,61,113] (.B 4811581 (.W 8388609 [3,5,7,13,47,1873] .L) (.W 8388609 [3,5,7,13,47,1873] .L)))) (.B 4194271 (.W 4194305 [3,5,7,13,61,113] (.B 4811581 (.W 8388609 [3,5,7,13,23,47] .L) (.W 8388609 [3,5,7,13,23,47] .L))) (.W 4194305 [3,5,7,11,13,61,113] (.B 4811581 (.W 8388609 [3,5,7,13,23,47,1873] .L) (.W 8388609 [3,5,7,13,23,47,1873] .L))))) (.B 2562943 (.B 4194271 (.W 4194305 [3,7,13,61,67,113] (.W 8388609 [3,5,7,13,47] .L)) (.W 4194305 [3,7,11,13,61,67,113] (.W 8388609 [3,5,7,13,47,1873] .L))) (.B 4194271 (.W 4194305 [3,5,7,13,61,67,113] (.W 8388609 [3,5,7,13,23,47] .L)) (.W 4194305 [3,5,7,11,13,61,67,113] (.W 8388609 [3,5,7,13,23,47,1873] .L))))))) (by decide +kernel)
private theorem p714 : G l336 l544 524289 := B 1048447 (by decide) p712 p713
private theorem p715 : G l336 l544 262145 := W [3] (by decide +kernel) p714
private theorem p716 : G l336 l340 262145 := B 524287 (by decide) p696 p715
private theorem p717 : G l336 l340 131073 := W [3,11,23,53] (by decide +kernel) p716
private theorem p718 : G l336 l338 131073 := B 262111 (by decide) p432 p717
private theorem p719 : G l336 l333 131073 := B 160183 (by decide) p431 p718
private theorem p720 : G l336 l333 65537 := W [3] (by decide +kernel) p719
private theorem p721 : G l561 l559 131073 := L (.W 262145 [3,23,53] (.B 524221 .U (.B 524287 .U (.W 524289 [3,5] (.W 1048577 [3,5,7] (.B 1281463 .U (.W 2097153 [3,5,7,13,59,71,1109] (.B 2405791 (.B 3844391 .U (.W 4194305 [3,7,13,113] (.B 4811581 .U (.W 8388609 [3,5,17,47,131,137] (.B 15377567 (.W 16777217 [3,5] (.W 33554433 [3,31,37,761] (.W 67108865 [3,7,47] (.W 134217729 [3,7,13,41] .L)))) (.W 16777217 [3,5,11,31] (.W 33554433 [3,5,7,11,19,31,37,79,761] (.B 61510271 (.W 67108865 [3,47] (.W 134217729 [3,7,13,41] .L)) (.W 67108865 [3,13,23,47,7669] (.B 100650623 (.W 134217729 [3,5,7,13] .L) (.B 123020543 (.W 134217729 [3,7,13,41] .L) (.W 134217729 [3,5,7,11,13,41] .L)))))))))))) (.B 3844391 (.W 4194305 [3,7] (.W 8388609 [3,47,137] (.B 9623167 (.B 15377563 (.W 16777217 [3,5] (.W 33554433 [3,5,31,761,1259] (.W 67108865 [3,47] (.W 134217729 [3,5,7,41,257] .L)))) (.W 16777217 [3,5] (.W 33554433 [3,31,761,1259] (.W 67108865 [3,5,47] .L)))) (.B 15377563 (.W 16777217 [3,5] (.W 33554433 [3,5,31,761] (.W 67108865 [3,7,47] .L))) (.W 16777217 [3,5] (.W 33554433 [3,31,761] (.W 67108865 [3,5,7,47] .L))))))) (.W 4194305 [3,7,13,67,113] (.W 8388609 [3,5,17,47,131,137] (.B 9623167 (.B 15377567 (.W 16777217 [3,5] (.W 33554433 [3,31,761,1259] .L)) (.W 16777217 [3,5,11,31] (.W 33554433 [3,5,11,19,31,79,761,1259] .L))) (.B 15377567 (.W 16777217 [3,5] (.W 33554433 [3,31,761] .L)) (.W 16777217 [3,5,11,17,31] (.W 33554433 [3,5,11,13,19,31,79,761] .L))))))))))))))) (by decide +kernel)
private theorem p722 : G l566 l562 1048577 := L .U (by decide +kernel)
private theorem p723 : G l569 l567 2097153 := L .U (by decide +kernel)
private theorem p724 : G l571 l570 2097153 := L .U (by decide +kernel)
private theorem p725 : G l573 l572 4194305 := L .U (by decide +kernel)
private theorem p726 : G l576 l574 8388609 := L .U (by decide +kernel)
private theorem p727 : G l578 l577 8388609 := L .U (by decide +kernel)
private theorem p728 : G l580 l579 33554433 := L .U (by decide +kernel)
private theorem p729 : G l582 l581 67108865 := L .U (by decide +kernel)
private theorem p730 : G l584 l583 134217729 := L .U (by decide +kernel)
private theorem p731 : G l586 l585 134217729 := L .U (by decide +kernel)
private theorem p732 : G l588 l587 134217729 := L .U (by decide +kernel)
private theorem p733 : G l590 l589 1073741825 := L (.B 2147483647 (.W 2147483649 [3,5,7,11,19,31,157] (.B 3220827647 (.W 4294967297 [3,5,47,9241] (.B 5248876543 (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,29] .L)) (.W 8589934593 [3,7] (.W 17179869185 [3,5,7,29,31] .L)))) (.W 4294967297 [3,5,11,23,43,47,109,431,9241,21407] (.B 5248876543 (.B 8169495127 (.W 8589934593 [3,5,7,101] (.W 17179869185 [3,5,11,29,31,43,109] .L)) (.W 8589934593 [3,5,7,101,127] (.B 12883310591 (.W 17179869185 [3,5,7,29] .L) (.W 17179869185 [3,5,7,11,23,29,31,43,109,199] .L)))) (.B 8169495127 (.W 8589934593 [3,5,7,101] (.W 17179869185 [3,5,11,29,31,43,47,109] .L)) (.W 8589934593 [3,5,7,101,127] (.B 12883310591 (.W 17179869185 [3,5,7,29,31] .L) (.B 14977751231 .L (.W 17179869185 [3,5,7,11,23,29,31,43,47,109,199] .L))))))))) (.W 2147483649 [3,5,7,11,19,31,157] (.B 3220827647 (.W 4294967297 [3,5,47] (.B 5248876543 (.W 8589934593 [3,7] .L) (.W 8589934593 [3,7] .L))) (.W 4294967297 [3,5,11,23,43,47,109,431,21407] (.B 5248876543 (.B 8169495127 (.W 8589934593 [3,5,7,101] .L) (.W 8589934593 [3,5,7,101,127] .L)) (.B 8169495127 (.W 8589934593 [3,5,7,101] .L) (.W 8589934593 [3,5,7,101,127] .L))))))) (by decide +kernel)
private theorem p734 : G l575 l591 1073741825 := L (.B 2147483647 (.W 2147483649 [3,5,7,11,19,31,157,349] (.B 3220827647 (.W 4294967297 [3,5,19,47,9241] (.B 5248876543 (.W 8589934593 [3,5,7] (.B 16340961631 .L (.W 17179869185 [3,5,7] .L))) (.W 8589934593 [3,5,7] .L))) (.W 4294967297 [3,5,11,19,23,43,47,109,431,9241,21407] (.B 5248876543 (.B 6442432511 (.B 8169495127 (.W 8589934593 [3,7] .L) (.W 8589934593 [3,7] .L)) (.B 8169495127 (.W 8589934593 [3,5,7,101] .L) (.W 8589934593 [3,5,7,47,101,127] .L))) (.B 6442432511 (.B 8169495127 (.W 8589934593 [3,7] .L) (.W 8589934593 [3,7] .L)) (.B 8169495127 (.W 8589934593 [3,5,7,101] .L) (.W 8589934593 [3,5,7,47,101,127] .L))))))) (.W 2147483649 [3,5,7,11,19,31,157,349] (.B 3220827647 (.W 4294967297 [3,5,19,47] (.B 5248876543 (.W 8589934593 [3,5,7] .L) (.W 8589934593 [3,5,7] .L))) (.W 4294967297 [3,5,11,19,23,43,47,109,431,21407] (.B 5248876543 (.B 6442432511 (.B 8169495127 (.W 8589934593 [7] .L) (.W 8589934593 [3,7] .L)) (.B 8169495127 (.W 8589934593 [5,7,101] .L) (.W 8589934593 [3,5,7,47,101,127] .L))) (.B 6442432511 (.B 8169495127 (.W 8589934593 [7] .L) (.W 8589934593 [3,7] .L)) (.B 8169495127 (.W 8589934593 [5,7,101] .L) (.W 8589934593 [3,5,7,47,101,127] .L)))))))) (by decide +kernel)
private theorem p735 : G l575 l589 1073741825 := B 2147477503 (by decide) p733 p734
private theorem p736 : G l575 l589 536870913 := W [3,5,7,13,19,37,47,691,1151,7681,51349] (by decide +kernel) p735
private theorem p737 : G l575 l589 268435457 := W [3,5,7,29,31,47,233,967] (by decide +kernel) p736
private theorem p738 : G l575 l589 134217729 := W [3,5,11,13,1223,4219] (by decide +kernel) p737
private theorem p739 : G l575 l587 134217729 := B 246041087 (by decide) p732 p738
private theorem p740 : G l575 l585 134217729 := B 230956007 (by decide) p731 p739
private theorem p741 : G l575 l583 134217729 := B 156018241 (by decide) p730 p740
private theorem p742 : G l575 l583 67108865 := W [3,5,7,13,17,19,139] (by decide +kernel) p741
private theorem p743 : G l575 l581 67108865 := B 123020543 (by decide) p729 p742
private theorem p744 : G l575 l581 33554433 := W [3,5,13,47,53,61,7669] (by decide +kernel) p743
private theorem p745 : G l575 l579 33554433 := B 61510271 (by decide) p728 p744
private theorem p746 : G l575 l579 16777217 := W [3,5,11,13,19,31,79,1259] (by decide +kernel) p745
private theorem p747 : G l575 l579 8388609 := W [3,5,7,11,31] (by decide +kernel) p746
private theorem p748 : G l575 l577 8388609 := B 15377567 (by decide) p727 p747
private theorem p749 : G l575 l574 8388609 := B 12581357 (by decide) p726 p748
private theorem p750 : G l568 l592 8388609 := L (.B 12581357 (.W 16777217 [3,5] (.W 33554433 [3,5,31,79] (.W 67108865 [3,7,47,61] (.W 134217729 [3,5,7,13] (.B 156018241 (.W 268435457 [3,13] (.W 536870913 [3,5,233,5683] (.W 1073741825 [3,11,1201] .L))) (.W 268435457 [3,5,13] (.W 536870913 [3,5,7,233] .L))))))) (.B 15377567 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] (.W 67108865 [3,5,7,47] (.W 134217729 [3,7,13] (.W 268435457 [3,5,13,281] (.W 536870913 [3,5,233] .L)))))) (.W 16777217 [3,5,7,11,17,31] (.W 33554433 [3,5,11,13,19,31,79] (.B 61510271 (.W 67108865 [3,5,7,47] (.W 134217729 [3,7,13] (.W 268435457 [3,5,13,37] .L))) (.W 67108865 [3,5,7,13,47,53,2671,7669] (.B 123020543 (.W 134217729 [3,7,13] (.W 268435457 [3,5,13] .L)) (.W 134217729 [3,5,7,13,17,19] (.B 156018241 (.W 268435457 [3,5,11,13,59,1223] .L) (.B 246041087 (.W 268435457 [3,5,13] .L) (.W 268435457 [3,5,11,13,59,1223,4219,11287] .L))))))))))) (by decide +kernel)
private theorem p751 : G l568 l574 8388609 := B 9623167 (by decide) p749 p750
private theorem p752 : G l568 l574 4194305 := W [3,5,7,47,131] (by decide +kernel) p751
private theorem p753 : G l568 l572 4194305 := B 6291437 (by decide) p725 p752
private theorem p754 : G l568 l572 2097153 := W [3,5,7,13,67,113] (by decide +kernel) p753
private theorem p755 : G l568 l570 2097153 := B 3844391 (by decide) p724 p754
private theorem p756 : G l568 l567 2097153 := B 2405791 (by decide) p723 p755
private theorem p757 : G l568 l567 1048577 := W [3,5,7,59,71,1109] (by decide +kernel) p756
private theorem p758 : G l595 l593 2097153 := L .U (by decide +kernel)
private theorem p759 : G l597 l596 4194305 := L .U (by decide +kernel)
private theorem p760 : G l599 l598 4194305 := L (.W 8388609 [3,5,7,47] (.W 16777217 [3,5] (.W 33554433 [3,5,31,37,79,227] (.W 67108865 [3,47] (.W 134217729 [3,5,7,13] (.B 156018241 (.W 268435457 [3] (.W 536870913 [5,17,71,233,5683] (.W 1073741825 [3] (.B 1231764991 (.B 2147477503 (.B 2147483647 (.W 2147483649 [5,7] (.W 4294967297 [3,5,11,9241] (.W 8589934593 [3,7,11,23] (.W 17179869185 [3,5,29,83857] .L)))) (.W 2147483649 [5,7] (.W 4294967297 [3,5,11] (.W 8589934593 [3,7,11,23] (.W 17179869185 [3,29,83857] .L))))) (.B 2147483647 (.W 2147483649 [5,7] (.W 4294967297 [3,11,9241] (.W 8589934593 [3,5,7,11,23] (.W 17179869185 [3,5,83857] .L)))) (.W 2147483649 [5,7] (.W 4294967297 [3,11] (.W 8589934593 [3,5,7,11,23] .L))))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [5,7] (.W 4294967297 [3,5,9241] (.W 8589934593 [3,7,11,23,419] .L))) (.W 2147483649 [5,7] (.W 4294967297 [3,5] (.W 8589934593 [3,7,11,23,419] .L)))) (.B 2147483647 (.W 2147483649 [5,7] (.W 4294967297 [3,9241] (.W 8589934593 [3,5,7,11,23,419] .L))) (.W 2147483649 [5,7] (.W 4294967297 [3] (.W 8589934593 [5,7,11,23,419] .L))))))))) (.W 268435457 [3,5] (.W 536870913 [3,5,7,17,71,233] (.W 1073741825 [3,7,19] (.B 1231764991 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,47,9241] .L)) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L)) (.B 2147483647 (.W 2147483649 [3,5] .L) (.W 2147483649 [3,5] .L))))))))))))) (by decide +kernel)
private theorem p761 : G l602 l600 134217729 := L (.W 268435457 [3] (.B 402651967 (.W 536870913 [7,17,233,5683] (.W 1073741825 [3,7] (.B 1231764991 .U (.B 2147483647 .U (.W 2147483649 [3,5,7] (.W 4294967297 [3,5] (.B 8588877823 .U (.W 8589934593 [3,7,23,419] (.W 17179869185 [3,37] (.B 19708239871 (.W 34359738369 [3,5,31,269] (.W 68719476737 [3,5,4937] (.B 137422045183 (.W 137438953473 [3,7,223] (.B 206157807103 (.W 274877906945 [3,5,619] (.W 549755813889 [3,5,7,13] .L)) (.W 274877906945 [3,5,619] (.W 549755813889 [3,7,13] .L)))) (.W 137438953473 [3,7,223] (.B 206157807103 (.W 274877906945 [3,619] .L) (.W 274877906945 [3,619] .L)))))) (.W 34359738369 [3,5,31,269] (.W 68719476737 [3,5] (.B 137422045183 (.W 137438953473 [3,7,17,223] .L) (.W 137438953473 [3,7,17,223] .L)))))))))))))) (.W 536870913 [7,17,233,5683] (.W 1073741825 [3] (.B 1231764991 (.B 2147483647 (.W 2147483649 [5,7,43] (.W 4294967297 [3,11,9241] (.B 6442431487 (.B 8588877823 (.W 8589934593 [3,7,23] (.B 12884862973 (.W 17179869185 [3,5,83857] .L) (.W 17179869185 [3,5,83857] .L))) (.W 8589934593 [3,7,23] (.B 12884862973 (.W 17179869185 [3,5,83857] .L) (.W 17179869185 [3,5,83857] .L)))) (.B 8588877823 (.W 8589934593 [3,7,23] (.W 17179869185 [3,5,83857] .L)) (.W 8589934593 [3,7,23] (.W 17179869185 [3,5,83857] .L)))))) (.W 2147483649 [5,7,43] (.W 4294967297 [3,11] (.B 6442431487 (.B 8588877823 (.W 8589934593 [3,7,23] .L) (.W 8589934593 [3,7,23] .L)) (.B 8588877823 (.W 8589934593 [3,7,23] .L) (.W 8589934593 [3,7,23] .L)))))) (.B 2147483647 (.W 2147483649 [5,7,43] (.W 4294967297 [3,9241] (.B 6442431487 (.B 8588877823 (.W 8589934593 [3,7,23,419] .L) (.W 8589934593 [3,7,23,419] .L)) (.B 8588877823 (.W 8589934593 [3,7,23,419] .L) (.W 8589934593 [3,7,23,419] .L))))) (.W 2147483649 [5,7,43] (.W 4294967297 [3] (.B 6442431487 (.B 8588877823 (.W 8589934593 [7,23,419] .L) (.W 8589934593 [7,23,419] .L)) (.B 8588877823 (.W 8589934593 [7,23,419] .L) (.W 8589934593 [7,23,419] .L))))))))))) (by decide +kernel)
private theorem p762 : G l601 l603 134217729 := L (.W 268435457 [3,5] (.B 402651967 (.W 536870913 [3,7,17,233] (.W 1073741825 [3,7,19] (.B 1231764991 (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,17,47,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,11,17,47] .L))) (.B 2147483647 (.W 2147483649 [3,5] (.W 4294967297 [3,5,17,47,113,9241] .L)) (.W 2147483649 [3,5] (.W 4294967297 [3,5,17,47,113] .L)))))) (.W 536870913 [3,7,17,233] (.W 1073741825 [3,7,19] (.B 1231764991 (.B 2147483647 (.W 2147483649 [3,5,43] .L) (.W 2147483649 [3,5,43] .L)) (.B 2147483647 (.W 2147483649 [3,5,43] .L) (.W 2147483649 [3,5,43] .L))))))) (by decide +kernel)
private theorem p763 : G l601 l600 134217729 := B 156018241 (by decide) p761 p762
private theorem p764 : G l601 l600 67108865 := W [3,5,7,11,13] (by decide +kernel) p763
private theorem p765 : G l601 l600 33554433 := W [3,47] (by decide +kernel) p764
private theorem p766 : G l601 l600 16777217 := W [3,19,29,31,37,79] (by decide +kernel) p765
private theorem p767 : G l601 l600 8388609 := W [3,5] (by decide +kernel) p766
private theorem p768 : G l601 l600 4194305 := W [3,5,47] (by decide +kernel) p767
private theorem p769 : G l594 l604 4194305 := L (.W 8388609 [3,5,7,47,131] (.B 15377567 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,37] (.W 67108865 [3,7,47] (.W 134217729 [3,5,7,13] (.W 268435457 [3,5,281] .L))))) (.W 16777217 [3,5,11,19,31] (.W 33554433 [3,5,7,11,13,19,29,31,37,79,113] (.B 61510271 (.W 67108865 [3,47] (.W 134217729 [3,5,7,13] .L)) (.W 67108865 [3,5,13,47,53,7669] (.B 123020543 (.W 134217729 [3,5,7,13] .L) (.W 134217729 [3,5,7,11,13,19,17291] .L)))))))) (by decide +kernel)
private theorem p770 : G l594 l600 4194305 := B 6291437 (by decide) p768 p769
private theorem p771 : G l594 l598 4194305 := B 6290681 (by decide) p760 p770
private theorem p772 : G l594 l596 4194305 := B 4811581 (by decide) p759 p771
private theorem p773 : G l594 l596 2097153 := W [3,7,13,113] (by decide +kernel) p772
private theorem p774 : G l594 l593 2097153 := B 3844391 (by decide) p758 p773
private theorem p775 : G l565 l605 2097153 := L (.B 3844391 (.W 4194305 [3,7] (.W 8388609 [3,5,7,47] (.B 9623167 (.B 15377563 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,1259] (.W 67108865 [3,47] (.W 134217729 [3,5,7,13,257] .L)))) (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,1259] (.W 67108865 [3,5,47] .L)))) (.B 15377563 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31] (.W 67108865 [3,7,47] .L))) (.W 16777217 [3,5] (.W 33554433 [3,5,29,31] (.W 67108865 [3,5,7,47] .L))))))) (.W 4194305 [3,7,13,67,113] (.B 6290681 (.W 8388609 [3,5,7,47] (.B 9623167 (.W 16777217 [3,5] (.W 33554433 [3,5,31,79,227,1259] (.W 67108865 [3,47] .L))) (.W 16777217 [3,5] (.W 33554433 [3,5,31,79,227] .L)))) (.B 6291437 (.W 8388609 [3,5,47] (.B 9623167 (.W 16777217 [3,5] (.W 33554433 [3,19,29,31,79,1259] (.W 67108865 [3,47] .L))) (.W 16777217 [3,5] (.W 33554433 [3,19,29,31,79] .L)))) (.W 8388609 [3,5,7,47,131] (.B 9623167 (.B 15377567 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,1259] (.W 67108865 [3,7,47] .L))) (.W 16777217 [3,5,11,19,31] (.W 33554433 [3,5,11,13,19,29,31,79,113,1259] .L))) (.B 15377567 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31] .L)) (.W 16777217 [3,5,11,17,19,31] (.W 33554433 [3,5,11,13,19,29,31,79,113] .L))))))))) (by decide +kernel)
private theorem p776 : G l565 l593 2097153 := B 2405791 (by decide) p774 p775
private theorem p777 : G l565 l593 1048577 := W [3,5,7,59,71,1109] (by decide +kernel) p776
private theorem p778 : G l565 l567 1048577 := B 2096893 (by decide) p757 p777
private theorem p779 : G l565 l562 1048577 := B 1281463 (by decide) p722 p778
private theorem p780 : G l565 l562 524289 := W [3,5,7] (by decide +kernel) p779
private theorem p781 : G l608 l606 1048577 := L (.W 2097153 [3,7,59,71,1109] (.B 2405791 .U (.B 3145721 .U (.W 4194305 [3,5,7,13,67,113] (.W 8388609 [3,5,17,23,47] (.B 9623167 (.B 12581357 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,1259] (.W 67108865 [3,5,47,61] (.W 134217729 [3,5,7,19] (.B 164027263 (.W 268435457 [3,5,13] (.W 536870913 [3,5,29,233] .L)) (.W 268435457 [3,5,13] (.W 536870913 [3,5,29,233] .L))))))) (.W 16777217 [3,5,7] (.W 33554433 [3,31,1259] (.W 67108865 [3,5,47,61] (.W 134217729 [3,5,7] (.B 164027263 (.W 268435457 [3,5,7,13] .L) (.W 268435457 [3,5,7,13] .L))))))) (.B 16777183 (.W 16777217 [3,5,7,11,31] (.W 33554433 [3,5,11,19,31,97,1259] (.W 67108865 [3,5,13,47,61,7669,10357] (.B 100663097 (.W 134217729 [3,5,7] .L) (.W 134217729 [3,5,7,11,17,19,139] (.B 164027263 (.B 230956007 .L (.W 268435457 [3,5,11,13,1223,4219] .L)) (.B 230956007 .L (.W 268435457 [3,5,11,13,1223,4219] .L)))))))) (.W 16777217 [3,5,7,11,31,47] (.W 33554433 [3,5,11,19,31,97,1259] (.W 67108865 [3,5,13,19,47,61,7669,10357] (.W 134217729 [3,5,7,11,17,139] .L)))))) (.B 12581357 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] (.W 67108865 [3,5,7,47,61] (.W 134217729 [3,7,19] .L)))) (.W 16777217 [3,5,7] (.W 33554433 [3,31] (.W 67108865 [3,5,7,47,61] (.W 134217729 [3,7] .L))))) (.B 16777183 (.W 16777217 [3,5,7,11,17,31] (.W 33554433 [3,5,11,13,19,31,97] (.W 67108865 [3,5,7,13,47,2671,7669,10357] (.B 100663097 .L (.W 134217729 [3,5,7,11,17,19] .L))))) (.W 16777217 [3,5,7,11,17,31,47] (.W 33554433 [3,5,11,13,19,31,97] (.W 67108865 [3,5,7,13,19,47,2671,7669,10357] .L))))))))))) (by decide +kernel)
private theorem p782 : G l611 l609 2097153 := L (.W 4194305 [3,5,7] (.B 4811581 .U (.W 8388609 [3,5,47] (.W 16777217 [3,5,7,19] (.W 33554433 [3,29,31,37] (.W 67108865 [3,5,47] (.W 134217729 [3,5,7,13] (.B 164027263 (.B 201326143 (.W 268435457 [3,5] (.W 536870913 [3,5,7,17,233] (.W 1073741825 [3,7,19] (.B 1231764991 (.B 2147483647 (.W 2147483649 [3,5,7,11] .L) (.W 2147483649 [3,5,7,11] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,11] .L) (.W 2147483649 [3,5,7,11] .L)))))) (.W 268435457 [3,5] (.W 536870913 [3,5,7,17,233] (.W 1073741825 [3,5,7,19] .L)))) (.B 201326143 (.W 268435457 [3,5] (.W 536870913 [3,5,7,17,233] (.W 1073741825 [3,5,7,19] .L))) (.W 268435457 [3,5] (.W 536870913 [3,7,17,233] (.W 1073741825 [3,5,7,19] .L)))))))))))) (by decide +kernel)
private theorem p783 : G l613 l612 4194305 := L (.B 6290681 .U (.W 8388609 [3,5,17,23,47] (.B 9623161 (.B 16777183 .U (.W 16777217 [3,5,7,11,19,31,47] (.W 33554433 [3,5,11,19,29,31,97,113,1571] (.W 67108865 [3,5,13,19,47,7669,10357] (.B 76985287 (.W 134217729 [3,5,7,11,17,17291] (.B 164027263 (.W 268435457 [3,5,7,29,43,1223,1319,4219] (.B 402603647 (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,19] (.B 2147483647 (.W 2147483649 [3,7,19,137] .L) (.W 2147483649 [3,7,19,137] .L)))) (.W 536870913 [3,5,7,31,47,233,2749] (.B 805304831 (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,5,7] .L) (.W 2147483649 [3,5,7] .L))) (.W 1073741825 [3,5,7,19,37,53,51349] (.B 1531966613 (.B 2147483647 (.W 2147483649 [3,5,7] .L) (.W 2147483649 [3,5,7] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,13,17,19,3929] .L) (.W 2147483649 [3,5,7,13,17,19,3929] .L)))))))) (.W 268435457 [3,5,7,29,43,1223,1319,4219] (.B 402603647 (.W 536870913 [3,7,233] (.W 1073741825 [3,5,19] .L)) (.W 536870913 [3,5,7,31,47,233,2749,3697] (.B 805304831 (.W 1073741825 [3,5,7,19] .L) (.W 1073741825 [3,5,7,13,19,37,53,51349] .L))))))) (.W 134217729 [3,5,7,11,17,107,17291] (.B 164027263 (.W 268435457 [3,5,7,17,29,1223,1319,4219] (.B 402603647 (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,19] .L)) (.B 461911727 (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19] .L)) (.W 536870913 [3,5,7,31,47,233] (.B 805304831 (.W 1073741825 [3,7,19] .L) (.W 1073741825 [3,5,7,19,37,51349] .L)))))) (.W 268435457 [3,5,7,17,29,1223,1319,4219] (.B 402603647 (.W 536870913 [3,7,233] .L) (.B 461911727 (.W 536870913 [3,7,233] .L) (.W 536870913 [3,5,7,31,47,233,3697] (.B 805304831 .L (.W 1073741825 [3,5,7,13,19,37,51349] .L))))))))))))) (.B 16777183 (.W 16777217 [3,5,7,11,19,31] (.W 33554433 [3,5,11,19,29,31,97,113] (.W 67108865 [3,5,13,29,47,61,7669,10357] (.B 100663097 (.W 134217729 [3,5,7] (.B 153970591 (.B 164027263 (.W 268435457 [3,5] (.W 536870913 [3,5,7,23,43,233] .L)) (.W 268435457 [3,5] .L)) (.B 164027263 (.W 268435457 [3,5] .L) (.W 268435457 [3,5] .L)))) (.W 134217729 [3,5,7,11,19,17291] (.B 153970591 (.B 164027263 (.W 268435457 [3,5,1223,1319,4219] .L) (.W 268435457 [3,5,1223,1319,4219] .L)) (.B 164027263 (.W 268435457 [3,5,19,1223,1319,4219] .L) (.W 268435457 [3,5,19,1223,1319,4219] .L)))))))) (.W 16777217 [3,5,7,11,19,31,47] (.W 33554433 [3,5,11,19,29,31,97,113] (.W 67108865 [3,5,13,19,29,47,61,7669,10357] (.W 134217729 [3,5,7,11,17,17291] .L)))))))) (by decide +kernel)
private theorem p784 : G l610 l614 4194305 := L (.B 6290681 (.W 8388609 [3,47] (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,37,227] (.W 67108865 [3,5,47] (.W 134217729 [3,5,7,13,19] .L)))) (.W 16777217 [3,5,7] (.W 33554433 [3,31,37,227] (.W 67108865 [3,5,47] (.W 134217729 [3,5,7,13] .L)))))) (.W 8388609 [3,5,17,23,47] (.B 16777183 (.W 16777217 [3,5,7,11,19,31] (.W 33554433 [3,5,7,11,19,29,31,37,97,113] (.W 67108865 [3,5,13,47,7669,10357] .L))) (.W 16777217 [3,5,7,11,19,31,47] (.W 33554433 [3,5,7,11,19,29,31,37,97,113] (.W 67108865 [3,5,13,19,47,7669,10357] .L)))))) (by decide +kernel)
private theorem p785 : G l610 l612 4194305 := B 4811581 (by decide) p783 p784
private theorem p786 : G l610 l612 2097153 := W [3,5,7,13,113] (by decide +kernel) p785
private theorem p787 : G l610 l609 2097153 := B 3145721 (by decide) p782 p786
private theorem p788 : G l607 l615 2097153 := L (.B 3145721 (.W 4194305 [3,5,7] (.W 8388609 [3,5,47] (.B 9623167 (.W 16777217 [3,5,7,19] (.W 33554433 [3,29,31,1259] (.W 67108865 [3,5,47] .L))) (.W 16777217 [3,5,7,19] (.W 33554433 [3,29,31] .L))))) (.W 4194305 [3,5,7,13,67,113] (.B 6290681 (.W 8388609 [3,47] (.B 9623167 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,227,1259] .L)) (.W 16777217 [3,5,7] (.W 33554433 [3,31,227,1259] .L))) (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,227] .L)) (.W 16777217 [3,5,7] (.W 33554433 [3,31,227] .L))))) (.W 8388609 [3,5,17,23,47] (.B 9623167 (.B 16777183 (.W 16777217 [3,5,7,11,19,31] (.W 33554433 [3,5,11,19,29,31,97,113,1259] .L)) (.W 16777217 [3,5,7,11,19,31,47] (.W 33554433 [3,5,11,19,29,31,97,113,1259] .L))) (.B 16777183 (.W 16777217 [3,5,7,11,17,19,31] (.W 33554433 [3,5,11,13,19,29,31,97,113] .L)) (.W 16777217 [3,5,7,11,17,19,31,47] (.W 33554433 [3,5,11,13,19,29,31,97,113] .L)))))))) (by decide +kernel)
private theorem p789 : G l607 l609 2097153 := B 2405791 (by decide) p787 p788
private theorem p790 : G l607 l609 1048577 := W [3,7,59,71,1109] (by decide +kernel) p789
private theorem p791 : G l607 l606 1048577 := B 2096893 (by decide) p781 p790
private theorem p792 : G l619 l616 2097153 := L (.W 4194305 [3,5,7] (.B 4811581 (.W 8388609 [3,5,47] (.B 9623161 (.W 16777217 [3,5,7,19] (.W 33554433 [3,31,79,1571] (.W 67108865 [3,5,47] (.B 76985287 (.W 134217729 [3,5,7] (.B 156018241 .U (.B 201326143 .U (.W 268435457 [3,5,13,43] (.W 536870913 [3,7,233] (.W 1073741825 [3,5,7,19] (.B 2147483647 (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,47,227,379,9241,21407] (.B 5248876543 (.B 8169495127 (.W 8589934593 [3,7] (.W 17179869185 [3,5,29] .L)) (.W 8589934593 [3,7,281] (.W 17179869185 [3,5,7] .L))) (.B 8169495127 (.W 8589934593 [3,7] (.W 17179869185 [3,5,29] .L)) (.W 8589934593 [3,7,281] (.W 17179869185 [3,5,7,31] .L)))))) (.W 2147483649 [3,5,7] (.W 4294967297 [3,5,47,227,379,21407] (.B 5248876543 (.B 8169495127 (.W 8589934593 [3,7] .L) (.W 8589934593 [3,7,281] .L)) (.B 8169495127 (.W 8589934593 [3,7] .L) (.W 8589934593 [3,7,281] .L)))))))))))) (.W 134217729 [3,5,7] (.B 156018241 (.B 201326143 (.W 268435457 [3,13] (.W 536870913 [3,5,7,233,5683] (.W 1073741825 [3,5] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,7,11] (.W 4294967297 [3,151,9241,21407] (.W 8589934593 [3,5,7,23] .L))) (.W 2147483649 [3,7,11] (.W 4294967297 [3,151,21407] .L))) (.B 2147483647 (.W 2147483649 [3,7,11] (.W 4294967297 [3,9241,21407] (.W 8589934593 [3,5,7,23,113] .L))) (.W 2147483649 [3,7,11] (.W 4294967297 [3,21407] .L))))))) (.W 268435457 [3,13] (.W 536870913 [3,7,233,5683] (.W 1073741825 [3,5] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,7] .L) (.W 2147483649 [3,7] .L)) (.B 2147483647 (.W 2147483649 [3,7] .L) (.W 2147483649 [3,7] .L))))))) (.B 201326143 (.W 268435457 [3,5,13] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,7,19] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,5,7,11] .L) (.W 2147483649 [3,5,7,11] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,11] .L) (.W 2147483649 [3,5,7,11] .L)))))) (.W 268435457 [3,5,13] (.W 536870913 [3,7,233] (.W 1073741825 [3,5,7,19] .L)))))))))) (.W 16777217 [3,5,7,19] (.W 33554433 [3,31,79] (.W 67108865 [3,5,47,61] (.W 134217729 [3,5,7] .L)))))) (.W 8388609 [3,5,47] (.W 16777217 [3,5,7,19] (.W 33554433 [3,31,37,79] (.W 67108865 [3,5,47] .L)))))) (by decide +kernel)
private theorem p793 : G l622 l620 4194305 := L (.W 8388609 [3,47] (.B 9623161 (.B 15377563 (.B 16777183 .U (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,1571] (.W 67108865 [3,5,47] (.B 76985287 .U (.W 134217729 [3,7,257] (.W 268435457 [3,5,7,13] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,19] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,7,13,19] (.W 4294967297 [3,5,59,151,9241,21407] .L)) (.W 2147483649 [3,7,13,19] .L)) (.B 2147483647 (.W 2147483649 [3,7,13,19] (.W 4294967297 [3,5,59,9241,21407] .L)) (.W 2147483649 [3,7,13,19] .L)))))))))))) (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,1571] (.W 67108865 [3,5,47] (.B 76985287 (.W 134217729 [3,7,19] (.B 246041023 .U (.W 268435457 [3,5,13,43] (.W 536870913 [3,5,233] (.W 1073741825 [3,5,19] (.B 2147483647 .U (.W 2147483649 [3,7,17] (.W 4294967297 [3,5,11,379,21407] (.B 8169495127 (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,29] (.W 34359738369 [3,31,33773] (.W 68719476737 [3,5,7,71] (.W 137438953473 [3,5,223] .L))))) (.W 8589934593 [3,5,7,11] (.W 17179869185 [3,5,7,59] (.W 34359738369 [3,11,31,521,33773] (.W 68719476737 [3,5,7,71,1171] .L))))))))))))) (.W 134217729 [3,7,19] (.B 246041023 (.W 268435457 [3,5,13] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,19] (.B 1231764607 (.B 2147483647 (.W 2147483649 [3,7,17,37] .L) (.W 2147483649 [3,7,17,37] .L)) (.B 2147483647 (.W 2147483649 [3,7,17,37] .L) (.W 2147483649 [3,7,17,37] .L)))))) (.W 268435457 [3,5,13] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,19] .L))))))))) (.W 16777217 [3,5,7] (.W 33554433 [3,31,1571] (.W 67108865 [3,5,47] (.B 76985287 (.W 134217729 [3,7] (.B 246041023 (.W 268435457 [3,5,7,13,43] .L) (.W 268435457 [3,5,7,13,43] .L))) (.W 134217729 [3,7] (.B 246041023 (.W 268435457 [3,5,7,13] .L) (.W 268435457 [3,5,7,13] .L))))))))) (.B 15377563 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] (.W 67108865 [3,5,47,61] (.W 134217729 [3,7,19,257] (.B 153970591 (.W 268435457 [3,5,13] (.W 536870913 [3,5,23,233] .L)) (.W 268435457 [3,5,13] (.W 536870913 [3,5,233] .L))))))) (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] (.W 67108865 [3,5,47,61] (.W 134217729 [3,7,257] .L))))) (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] (.W 67108865 [3,5,47,61] (.W 134217729 [3,7,19] .L)))) (.W 16777217 [3,5,7] (.W 33554433 [3,31] (.W 67108865 [3,5,47,61] (.W 134217729 [3,7] .L)))))))) (by decide +kernel)
private theorem p794 : G l621 l623 4194305 := L (.W 8388609 [3,47] (.B 15377563 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,37] (.W 67108865 [3,5,47] .L))) (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,37] (.W 67108865 [3,5,47] .L)))) (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,37] (.W 67108865 [3,5,47] .L))) (.W 16777217 [3,5,7] (.W 33554433 [3,31,37] (.W 67108865 [3,5,47] .L)))))) (by decide +kernel)
private theorem p795 : G l621 l620 4194305 := B 4811581 (by decide) p793 p794
private theorem p796 : G l621 l620 2097153 := W [3,5,7] (by decide +kernel) p795
private theorem p797 : G l618 l624 2097153 := L (.W 4194305 [3,5,7,13,113] (.B 4811581 (.W 8388609 [3,5,23,47,131] (.B 9623161 (.B 12581357 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,31,79,1571] (.W 67108865 [3,47,61] (.B 76985287 (.W 134217729 [3,5,7,19] .L) (.W 134217729 [3,5,7,19] .L))))) (.W 16777217 [3,5] (.W 33554433 [3,31,79,1571] (.W 67108865 [3,5,47,61] .L)))) (.B 15377567 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,1571] (.W 67108865 [3,5,7,47] (.B 76985287 (.W 134217729 [3,7,19] .L) (.W 134217729 [3,7,19] .L))))) (.W 16777217 [3,5,7] (.W 33554433 [3,31,1571] (.W 67108865 [3,5,7,47] .L)))) (.B 16777183 (.W 16777217 [3,5,7,11,31] (.W 33554433 [3,5,11,19,31,79,1571] (.B 61510271 (.W 67108865 [3,5,47] .L) (.W 67108865 [3,5,13,47,7669] .L)))) (.W 16777217 [3,5,7,11,31,47] (.W 33554433 [3,5,11,19,31,79,1571] (.B 61510271 (.W 67108865 [3,5,47] .L) (.W 67108865 [3,5,13,19,47,7669] .L))))))) (.B 12581357 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,31,79] (.W 67108865 [3,47,61] .L))) (.W 16777217 [3,5] (.W 33554433 [3,31,79] (.W 67108865 [3,5,47,61] .L)))) (.B 15377567 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] (.W 67108865 [3,5,7,47,61] .L))) (.W 16777217 [3,5,7] (.W 33554433 [3,31] (.W 67108865 [3,5,7,47,61] .L)))) (.B 16777183 (.W 16777217 [3,5,7,11,31] (.W 33554433 [3,5,11,19,31,79] (.B 61510271 (.W 67108865 [3,5,47,61] .L) (.W 67108865 [3,5,13,29,47,61,7669] .L)))) (.W 16777217 [3,5,7,11,31,47] (.W 33554433 [3,5,11,19,31,79] (.B 61510271 .L (.W 67108865 [3,5,13,19,29,47,61,7669] .L))))))))) (.W 8388609 [3,5,23,47,131] (.B 12581357 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,31,37,79] .L)) (.W 16777217 [3,5] (.W 33554433 [3,31,37,79] .L))) (.B 15377567 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,37] .L)) (.W 16777217 [3,5,7] (.W 33554433 [3,31,37] .L))) (.B 16777183 (.W 16777217 [3,5,7,11,31] (.W 33554433 [3,5,7,11,19,31,37,79] .L)) (.W 16777217 [3,5,7,11,31,47] (.W 33554433 [3,5,7,11,19,31,37,79] .L)))))))) (by decide +kernel)
private theorem p798 : G l618 l620 2097153 := B 3844391 (by decide) p796 p797
private theorem p799 : G l618 l616 2097153 := B 3145721 (by decide) p792 p798
private theorem p800 : G l617 l625 2097153 := L (.B 3145721 (.W 4194305 [3,5,7] (.W 8388609 [3,5,47] (.B 9623167 (.W 16777217 [3,5,7,19] (.W 33554433 [3,31,79,1259] .L)) (.W 16777217 [3,5,7,19] (.W 33554433 [3,31,79] .L))))) (.B 3844391 (.W 4194305 [3,5,7] (.W 8388609 [3,47] (.B 9623167 (.B 15377563 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,1259] .L)) (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,1259] .L))) (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,1259] .L)) (.W 16777217 [3,5,7] (.W 33554433 [3,31,1259] .L)))) (.B 15377563 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] .L))) (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,5,7] (.W 33554433 [3,31] .L))))))) (.W 4194305 [3,5,7,13,67,113] (.W 8388609 [3,5,23,47,131] (.B 9623167 (.B 12581357 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,31,79,1259] .L)) (.W 16777217 [3,5] .L)) (.B 15377567 (.B 16777183 (.W 16777217 [3,5,7] (.W 33554433 [3,5,31,1259] .L)) (.W 16777217 [3,5,7] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,31] (.W 33554433 [3,5,11,19,31,79,1259] .L)) (.W 16777217 [3,5,7,11,31,47] .L)))) (.B 12581357 (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)) (.B 15377567 (.B 16777183 (.W 16777217 [3,5,7] .L) (.W 16777217 [3,5,7] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,17,31] .L) (.W 16777217 [3,5,7,11,17,31,47] .L))))))))) (by decide +kernel)
private theorem p801 : G l617 l616 2097153 := B 2405791 (by decide) p799 p800
private theorem p802 : G l617 l616 1048577 := W [3,5,7,59,71,1109] (by decide +kernel) p801
private theorem p803 : G l628 l626 2097153 := L (.W 4194305 [3,7] (.B 4811581 (.W 8388609 [3,5,47] (.B 9623161 (.W 16777217 [3,5,19] (.W 33554433 [3,29,31,79,1571] .L)) (.W 16777217 [3,5,19] (.W 33554433 [3,29,31,79] .L)))) (.W 8388609 [3,5,47] (.W 16777217 [3,5,19] (.W 33554433 [3,29,31,37,79] .L))))) (by decide +kernel)
private theorem p804 : G l627 l629 2097153 := L (.B 3844391 (.W 4194305 [3,5,7] (.B 4811581 (.W 8388609 [3,5,47] (.B 9623161 (.B 15377563 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,1571] .L)) (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,1571] .L))) (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,1571] .L)) (.W 16777217 [3,5] (.W 33554433 [3,29,31,1571] .L)))) (.B 15377563 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31] .L)) (.W 16777217 [3,5] (.W 33554433 [3,5,29,31] .L))) (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31] .L)) (.W 16777217 [3,5] (.W 33554433 [3,29,31] .L)))))) (.W 8388609 [3,5,47] (.B 15377563 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,37] .L)) (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,37] .L))) (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,37] .L)) (.W 16777217 [3,5] .L)))))) (.W 4194305 [3,5,7,13,113] (.B 4811581 (.B 6290681 (.W 8388609 [3,5,47] (.B 9623161 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,31,79,227,1571] .L)) (.W 16777217 [3,5] (.W 33554433 [3,31,79,227,1571] .L))) (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,31,79,227] .L)) (.W 16777217 [3,5] (.W 33554433 [3,31,79,227] .L))))) (.W 8388609 [3,5,23,47,131] (.B 9623161 (.B 15377567 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31,1571] .L)) (.W 16777217 [3,5] (.W 33554433 [3,29,31,1571] .L))) (.B 16777183 (.W 16777217 [3,5,11,19,31] (.W 33554433 [3,5,11,19,29,31,79,113,1571] .L)) (.W 16777217 [3,5,11,19,31,47] (.W 33554433 [3,5,11,19,29,31,79,113,1571] .L)))) (.B 15377567 (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,29,31] .L)) (.W 16777217 [3,5] .L)) (.B 16777183 (.W 16777217 [3,5,11,19,31] (.W 33554433 [3,5,11,19,29,31,79,113] .L)) (.W 16777217 [3,5,11,19,31,47] (.W 33554433 [3,5,11,19,29,31,79,113] .L))))))) (.B 6290681 (.W 8388609 [3,5,47] (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L))) (.W 8388609 [3,5,23,47,131] (.B 15377567 (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)) (.B 16777183 (.W 16777217 [3,5,11,19,31] .L) (.W 16777217 [3,5,11,19,31,47] .L)))))))) (by decide +kernel)
private theorem p805 : G l627 l626 2097153 := B 3145721 (by decide) p803 p804
private theorem p806 : G l564 l630 2097153 := L (.B 3145721 (.W 4194305 [3,7] (.W 8388609 [3,5,47] (.B 9623167 (.W 16777217 [3,5,19] .L) (.W 16777217 [3,5,19] .L)))) (.B 3844391 (.W 4194305 [3,5,7] (.W 8388609 [3,5,47] (.B 9623167 (.B 15377563 (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)) (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L))) (.B 15377563 (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)) (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)))))) (.W 4194305 [3,5,7,13,67,113] (.B 6290681 (.W 8388609 [3,5,47] (.B 9623167 (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)) (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)))) (.W 8388609 [3,5,23,47,131] (.B 9623167 (.B 15377567 (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)) (.B 16777183 (.W 16777217 [3,5,11,19,31] .L) (.W 16777217 [3,5,11,19,31,47] .L))) (.B 15377567 (.B 16777183 (.W 16777217 [3,5] .L) (.W 16777217 [3,5] .L)) (.B 16777183 (.W 16777217 [3,5,11,17,19,31] .L) (.W 16777217 [3,5,11,17,19,31,47] .L))))))))) (by decide +kernel)
private theorem p807 : G l564 l626 2097153 := B 2405791 (by decide) p805 p806
private theorem p808 : G l564 l626 1048577 := W [3,5,7,59,71,1109] (by decide +kernel) p807
private theorem p809 : G l564 l616 1048577 := B 2096893 (by decide) p802 p808
private theorem p810 : G l564 l606 1048577 := B 1281463 (by decide) p791 p809
private theorem p811 : G l564 l606 524289 := W [3,5,7] (by decide +kernel) p810
private theorem p812 : G l564 l562 524289 := B 1048573 (by decide) p780 p811
private theorem p813 : G l636 l631 4194305 := L .U (by decide +kernel)
private theorem p814 : G l640 l637 67108865 := L .U (by decide +kernel)
private theorem p815 : G l642 l641 134217729 := L (.B 191472811 .U (.W 268435457 [3] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,11] (.B 1231764607 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,7] (.W 4294967297 [3,5,151,4549,9241] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,29,163] .L)))) (.W 2147483649 [3,7] (.W 4294967297 [3,5,151,4549] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,29,163] .L))))) (.B 2147483647 (.W 2147483649 [3,7] (.W 4294967297 [3,151,4549,9241] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5,163] .L)))) (.W 2147483649 [3,7] (.W 4294967297 [3,151,4549] (.W 8589934593 [3,5,7] .L))))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,7] (.W 4294967297 [3,5,4549,9241] (.W 8589934593 [3,5,7,113] .L))) (.W 2147483649 [3,7] (.W 4294967297 [3,5,4549] (.W 8589934593 [3,5,7,113] .L)))) (.B 2147483647 (.W 2147483649 [3,7] (.W 4294967297 [3,4549,9241] (.W 8589934593 [3,5,7,113] .L))) (.W 2147483649 [3,7] (.W 4294967297 [3,4549] (.W 8589934593 [3,5,7,113] .L)))))))))) (by decide +kernel)
private theorem p816 : G l639 l643 134217729 := L (.B 191472811 (.W 268435457 [3] (.W 536870913 [3,5,7,17,233] (.W 1073741825 [3,5] (.B 1231764607 (.B 1531782487 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,5,7,31,151,9241] (.W 8589934593 [3,7] (.W 17179869185 [3,5,29] .L)))) (.W 2147483649 [3] (.W 4294967297 [3,5,7,31,151] (.W 8589934593 [3,7] .L)))) (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,7,31,151,9241] (.W 8589934593 [3,5,7] (.W 17179869185 [3,5] .L)))) (.W 2147483649 [3] (.W 4294967297 [3,7,31,151] (.W 8589934593 [3,5,7] .L))))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,5,31,151,9241] (.W 8589934593 [3,7,73] .L))) (.W 2147483649 [3] (.W 4294967297 [3,5,31,151] (.W 8589934593 [3,7,73] .L)))) (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,31,151,9241] (.W 8589934593 [3,5,7,73] .L))) (.W 2147483649 [3] (.W 4294967297 [3,31,151] (.W 8589934593 [3,5,7,73] .L)))))) (.B 1531782487 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,5,7,31,9241] (.W 8589934593 [3,7,113] .L))) (.W 2147483649 [3] (.W 4294967297 [3,5,7,31] (.W 8589934593 [3,7,113] .L)))) (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,7,31,9241] (.W 8589934593 [3,5,7,113] .L))) (.W 2147483649 [3] (.W 4294967297 [3,7,31] .L)))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,5,31,9241] (.W 8589934593 [3,7,73,113] .L))) (.W 2147483649 [3] (.W 4294967297 [3,5,31] .L))) (.B 2147483647 (.W 2147483649 [3] (.W 4294967297 [3,31,9241] (.W 8589934593 [3,5,7,73,113] .L))) (.W 2147483649 [3] (.W 4294967297 [3,31] .L))))))))) (.W 268435457 [3] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,5,11] (.B 1231764607 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] .L) (.W 2147483649 [3] .L)) (.B 2147483647 (.W 2147483649 [3] .L) (.W 2147483649 [3] .L))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3] .L) (.W 2147483649 [3] .L)) (.B 2147483647 (.W 2147483649 [3] .L) (.W 2147483649 [3] .L)))))))) (by decide +kernel)
private theorem p817 : G l639 l641 134217729 := B 164027263 (by decide) p815 p816
private theorem p818 : G l639 l641 67108865 := W [3,7,13] (by decide +kernel) p817
private theorem p819 : G l639 l637 67108865 := B 76985287 (by decide) p814 p818
private theorem p820 : G l639 l637 33554433 := W [3,5] (by decide +kernel) p819
private theorem p821 : G l638 l644 33554433 := L (.W 67108865 [3,5,11,13,47,53,1201,7669,10357] (.B 76985287 (.W 134217729 [3,5,7,11,13,19,6761] (.B 164027263 (.W 268435457 [3,5,7,43,1223,4219] (.W 536870913 [3,5,31,47,103,233,967,2749,5011] (.B 765891263 (.W 1073741825 [3,5] (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,7] .L) (.W 2147483649 [3,7] .L)) (.B 2147483647 (.W 2147483649 [3,7] .L) (.W 2147483649 [3,7] .L)))) (.W 1073741825 [3,5,7,11,19,37,47,53,51349] (.B 1610416127 (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,7] .L) (.W 2147483649 [3,7] .L)) (.B 2147483647 (.W 2147483649 [3,7] .L) (.W 2147483649 [3,7] .L))) (.B 2147477503 (.B 2147483647 (.W 2147483649 [3,5,7,11,17,14923] .L) (.W 2147483649 [3,5,7,11,17,14923] .L)) (.B 2147483647 (.W 2147483649 [3,5,7,11,17,349,14923] .L) (.W 2147483649 [3,5,7,11,17,349,14923] .L)))))))) (.W 268435457 [3,5,7,43,1223,4219] (.W 536870913 [3,5,31,47,103,233,967,2749,3697,5011] (.B 765891263 (.W 1073741825 [3,5] .L) (.W 1073741825 [3,5,7,11,13,19,37,47,53,51349] .L)))))) (.W 134217729 [3,5,7,11,13,19,107,6761] (.B 164027263 (.W 268435457 [3,5,7,17,1223,4219] (.B 461911727 (.W 536870913 [3,5,233] (.W 1073741825 [3,7,19] .L)) (.W 536870913 [3,5,7,31,47,103,233,967,5011] (.B 765891263 (.W 1073741825 [3] .L) (.W 1073741825 [3,5,7,11,19,37,47,51349] .L))))) (.W 268435457 [3,5,7,17,1223,4219] (.B 461911727 (.W 536870913 [3,5,233] .L) (.W 536870913 [3,5,7,31,47,103,233,967,3697,5011] (.B 765891263 .L (.W 1073741825 [3,5,7,11,13,19,37,47,51349] .L))))))))) (by decide +kernel)
private theorem p822 : G l638 l637 33554433 := B 47868203 (by decide) p820 p821
private theorem p823 : G l638 l637 16777217 := W [3,5,11,13,19,31,43,97,787,1571] (by decide +kernel) p822
private theorem p824 : G l638 l637 8388609 := W [3,5,7,11,31,1531] (by decide +kernel) p823
private theorem p825 : G l635 l645 8388609 := L (.W 16777217 [3,5,7,11,31,1531] (.W 33554433 [3,5,11,13,19,31,43,97,787] (.B 47868203 (.W 67108865 [3,5,61] (.W 134217729 [3,7,13] .L)) (.W 67108865 [3,5,11,13,29,47,53,61,1201,7669,10357] (.W 134217729 [3,5,7,11,13,19,6761] .L))))) (by decide +kernel)
private theorem p826 : G l635 l637 8388609 := B 9623161 (by decide) p824 p825
private theorem p827 : G l635 l637 4194305 := W [3,5,7,13,17,47] (by decide +kernel) p826
private theorem p828 : G l635 l631 4194305 := B 6291437 (by decide) p813 p827
private theorem p829 : G l634 l646 4194305 := L (.B 6291437 (.W 8388609 [3,7,47] (.W 16777217 [3,5,7,1531] (.W 33554433 [3,5,19,31,37] (.W 67108865 [3,5,11,47] (.W 134217729 [3,7,11,13] .L))))) (.W 8388609 [3,5,7,13,17,47] (.W 16777217 [3,5,7,11,31,1531] (.W 33554433 [3,5,7,11,13,19,31,37,43,97,787] (.B 47868203 (.W 67108865 [3,5] .L) (.W 67108865 [3,5,11,13,47,53,1201,7669,10357] .L)))))) (by decide +kernel)
private theorem p830 : G l634 l631 4194305 := B 4811581 (by decide) p828 p829
private theorem p831 : G l634 l631 2097153 := W [3,5,7,13,61,113] (by decide +kernel) p830
private theorem p832 : G l633 l647 2097153 := L (.W 4194305 [3,5,7,13,61,67,113] (.B 6291437 (.W 8388609 [3,7,47] (.B 9623167 (.W 16777217 [3,5,7,1531] (.W 33554433 [3,5,19,31,1259] .L)) (.W 16777217 [3,5,7,1531] (.W 33554433 [3,5,19,31] .L)))) (.W 8388609 [3,5,7,13,17,47] (.B 9623167 (.W 16777217 [3,5,7,11,31,1531] (.W 33554433 [3,5,11,13,19,31,43,97,787,1259] .L)) (.W 16777217 [3,5,7,11,17,31,1531] (.W 33554433 [3,5,11,13,19,31,43,97,787] .L)))))) (by decide +kernel)
private theorem p833 : G l633 l631 2097153 := B 2405791 (by decide) p831 p832
private theorem p834 : G l633 l631 1048577 := W [3,5,7,23,59,71,1109] (by decide +kernel) p833
private theorem p835 : G l632 l648 1048577 := L (.W 2097153 [3,5,7,23,59,71,1109] (.B 2405791 (.B 3844391 (.W 4194305 [3,7] (.B 4811581 (.W 8388609 [3,7,47] (.B 9623161 (.B 15377563 (.W 16777217 [3,5,1531] (.W 33554433 [3,5,31,1571] .L)) (.W 16777217 [3,5,1531] (.W 33554433 [3,5,31,1571] .L))) (.B 15377563 (.W 16777217 [3,5,1531] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,5,1531] (.W 33554433 [3,5,31] .L))))) (.W 8388609 [3,7,47] (.B 15377563 (.W 16777217 [3,5,1531] (.W 33554433 [3,5,31,37] .L)) (.W 16777217 [3,5,1531] .L))))) (.W 4194305 [3,7,13,61,113] (.B 4811581 (.B 6291437 (.W 8388609 [3,5,7,47] (.B 9623161 (.W 16777217 [3,5,1531] (.W 33554433 [3,5,19,31,79,1571] .L)) (.W 16777217 [3,5,1531] (.W 33554433 [3,5,19,31,79] .L)))) (.W 8388609 [3,5,7,13,47,131] (.B 9623161 (.B 15377567 (.W 16777217 [3,5,1531] (.W 33554433 [3,5,31,1571] .L)) (.W 16777217 [3,5,11,31,1531] (.W 33554433 [3,5,11,13,19,31,43,79,787,1571] .L))) (.B 15377567 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,11,31,1531] (.W 33554433 [3,5,11,13,19,31,43,79,787] .L)))))) (.B 6291437 (.W 8388609 [3,5,7,47] (.W 16777217 [3,5,1531] .L)) (.W 8388609 [3,5,7,13,47,131] (.B 15377567 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,11,31,1531] .L))))))) (.B 3844391 (.W 4194305 [3,7] (.W 8388609 [3,7,47] (.B 9623167 (.B 15377563 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,1531] .L)) (.B 15377563 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,1531] .L))))) (.W 4194305 [3,7,13,61,67,113] (.B 6291437 (.W 8388609 [3,5,7,47] (.B 9623167 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,1531] .L))) (.W 8388609 [3,5,7,13,47,131] (.B 9623167 (.B 15377567 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,11,31,1531] .L)) (.B 15377567 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,11,17,31,1531] .L))))))))) (by decide +kernel)
private theorem p836 : G l632 l631 1048577 := B 1281463 (by decide) p834 p835
private theorem p837 : G l632 l631 524289 := W [3,5,7] (by decide +kernel) p836
private theorem p838 : G l650 l649 1048577 := L (.W 2097153 [3,7,23,59,71,1109] (.B 2405791 (.B 3145721 (.W 4194305 [3,5,7] (.B 4811581 (.W 8388609 [3,7,47] (.B 9623161 (.W 16777217 [3,5,7,19,1531] (.W 33554433 [3,5,31,1571] .L)) (.W 16777217 [3,5,7,19,1531] (.W 33554433 [3,5,31] .L)))) (.W 8388609 [3,7,47] (.W 16777217 [3,5,7,19,1531] .L)))) (.W 4194305 [3,5,7,13,61,113] (.B 4811581 (.W 8388609 [3,5,7,13,17,23,47] (.B 9623161 (.B 16777183 (.W 16777217 [3,5,7,11,31,1531] (.W 33554433 [3,5,11,19,31,43,97,787,1571] .L)) (.W 16777217 [3,5,7,11,31,47,1531] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,31,1531] .L) (.W 16777217 [3,5,7,11,31,47,1531] .L)))) (.W 8388609 [3,5,7,13,17,23,47] (.B 16777183 (.W 16777217 [3,5,7,11,31,1531] .L) (.W 16777217 [3,5,7,11,31,47,1531] .L)))))) (.B 3145721 (.W 4194305 [3,5,7] (.W 8388609 [3,7,47] (.B 9623167 (.W 16777217 [3,5,7,19,1531] .L) (.W 16777217 [3,5,7,19,1531] .L)))) (.W 4194305 [3,5,7,13,61,67,113] (.W 8388609 [3,5,7,13,17,23,47] (.B 9623167 (.B 16777183 (.W 16777217 [3,5,7,11,31,1531] .L) (.W 16777217 [3,5,7,11,31,47,1531] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,17,31,1531] .L) (.W 16777217 [3,5,7,11,17,31,47,1531] .L)))))))) (by decide +kernel)
private theorem p839 : G l563 l651 1048577 := L (.W 2097153 [3,5,7,23,59,71,1109] (.B 2405791 (.B 3145721 (.W 4194305 [3,7] (.B 4811581 (.W 8388609 [3,5,7,47] (.B 9623161 (.W 16777217 [3,5,19,1531] .L) (.W 16777217 [3,5,19,1531] .L))) (.W 8388609 [3,5,7,47] .L))) (.B 3844391 (.W 4194305 [3,5,7] (.B 4811581 (.W 8388609 [3,7,47] (.B 9623161 (.B 15377563 (.B 16777183 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,1531] .L)) (.B 16777183 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,1531] .L))) (.B 15377563 (.B 16777183 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,1531] .L)) (.B 16777183 (.W 16777217 [3,5,1531] .L) (.W 16777217 [3,5,1531] .L))))) (.W 8388609 [3,7,47] .L))) (.W 4194305 [3,5,7,13,61,113] (.B 4811581 (.W 8388609 [3,5,7,13,23,47,131] (.B 9623161 (.B 15377567 .L (.B 16777183 (.W 16777217 [3,5,11,31,1531] .L) (.W 16777217 [3,5,11,31,47,1531] .L))) (.B 15377567 .L (.B 16777183 (.W 16777217 [3,5,11,31,1531] .L) (.W 16777217 [3,5,11,31,47,1531] .L))))) (.W 8388609 [3,5,7,13,23,47,131] .L))))) (.B 3145721 (.W 4194305 [3,7] (.W 8388609 [3,5,7,47] .L)) (.B 3844391 (.W 4194305 [3,5,7] (.W 8388609 [3,7,47] .L)) (.W 4194305 [3,5,7,13,61,67,113] (.W 8388609 [3,5,7,13,23,47,131] .L)))))) (by decide +kernel)
private theorem p840 : G l563 l649 1048577 := B 1281463 (by decide) p838 p839
private theorem p841 : G l563 l649 524289 := W [3,5,7] (by decide +kernel) p840
private theorem p842 : G l563 l631 524289 := B 1048573 (by decide) p837 p841
private theorem p843 : G l563 l562 524289 := B 1048447 (by decide) p812 p842
private theorem p844 : G l563 l562 262145 := W [3,5] (by decide +kernel) p843
private theorem p845 : G l560 l652 262145 := L (.W 524289 [3,5] (.B 1048447 (.W 1048577 [3,5,7] (.B 1281463 (.B 2096893 (.W 2097153 [3,7,59,71,1109] (.B 2405791 (.W 4194305 [3,5,7,13,113] (.B 4811581 (.W 8388609 [3,5,17,47] (.B 9623161 (.B 12581357 (.W 16777217 [3,5,7] .L) (.W 16777217 [3,5,7,11,31] .L)) (.B 12581357 .L (.W 16777217 [3,5,7,11,31] .L)))) (.W 8388609 [3,5,17,47] .L))) (.W 4194305 [3,5,7,13,67,113] (.W 8388609 [3,5,17,47] .L)))) (.W 2097153 [3,7,59,71,1109] (.B 2405791 (.W 4194305 [3,5,7,13,113] (.B 4811581 (.B 6290681 (.W 8388609 [3,47] .L) (.W 8388609 [3,5,17,47] .L)) (.B 6290681 (.W 8388609 [3,47] .L) (.W 8388609 [3,5,17,47] .L)))) (.W 4194305 [3,5,7,13,67,113] (.B 6290681 (.W 8388609 [3,47] .L) (.W 8388609 [3,5,17,47] .L)))))) (.B 2096893 (.W 2097153 [3,5,7,59,71,1109] (.B 2405791 (.B 3844391 (.W 4194305 [3,5,7] (.B 4811581 (.W 8388609 [3,47] .L) (.W 8388609 [3,47] .L))) (.W 4194305 [3,5,7,13,113] (.B 4811581 (.W 8388609 [3,5,47,131] .L) (.W 8388609 [3,5,47,131] .L)))) (.B 3844391 (.W 4194305 [3,5,7] (.W 8388609 [3,47] .L)) (.W 4194305 [3,5,7,13,67,113] (.W 8388609 [3,5,47,131] .L))))) (.W 2097153 [3,5,7,59,71,1109] (.B 2405791 (.B 3844391 (.W 4194305 [3,7] (.B 4811581 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,47] .L))) (.W 4194305 [3,7,13,113] (.B 4811581 (.B 6290681 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,47,131] .L)) (.B 6290681 .L (.W 8388609 [3,5,47,131] .L))))) (.B 3844391 (.W 4194305 [3,7] .L) (.W 4194305 [3,7,13,67,113] .L))))))) (.W 1048577 [3,5,7] (.B 1281463 (.W 2097153 [3,7,23,59,71,1109] (.B 2405791 (.W 4194305 [3,5,7,13,61,113] (.B 4811581 (.W 8388609 [3,5,7,13,17,47] .L) (.W 8388609 [3,5,7,13,17,47] .L))) (.W 4194305 [3,5,7,13,61,67,113] .L))) (.W 2097153 [3,5,7,23,59,71,1109] (.B 2405791 (.B 3844391 (.W 4194305 [3,7] .L) (.W 4194305 [3,7,13,61,113] .L)) (.B 3844391 (.W 4194305 [3,7] .L) (.W 4194305 [3,7,13,61,67,113] .L)))))))) (by decide +kernel)
private theorem p846 : G l560 l562 262145 := B 524287 (by decide) p844 p845
private theorem p847 : G l560 l562 131073 := W [3,23,53] (by decide +kernel) p846
private theorem p848 : G l560 l559 131073 := B 262111 (by decide) p721 p847
private theorem p849 : G l657 l653 524289 := L (.W 1048577 [3,5,7,17] (.W 2097153 [3,5,7,59,71,1109] (.B 2405791 (.B 2562943 (.W 4194305 [3,5,7,13,41,113] (.B 4811581 (.B 6291437 (.W 8388609 [3,5,47] (.B 9623161 (.W 16777217 [3,5,1447] (.W 33554433 [3,19,31,1571,2357] .L)) (.W 16777217 [3,5,1447] .L))) (.W 8388609 [3,5,7,29,47] (.B 9623161 (.B 15377657 (.W 16777217 [3,5,1447] .L) (.W 16777217 [3,5,7,11,31,1447] (.W 33554433 [3,5,11,13,19,31,1571,2357] .L))) (.B 15377657 (.W 16777217 [3,5,1447] .L) (.W 16777217 [3,5,7,11,31,1447] .L))))) (.B 6291437 (.W 8388609 [3,5,47] (.W 16777217 [3,5,1447] .L)) (.W 8388609 [3,5,7,29,47] (.B 15377657 (.W 16777217 [3,5,1447] .L) (.W 16777217 [3,5,7,11,31,1447] .L)))))) (.W 4194305 [3,5,7,13,41,113] (.B 4811581 (.B 6291437 (.W 8388609 [3,47] (.B 9623161 (.W 16777217 [3,5,1447] .L) (.W 16777217 [3,5,1447] .L))) (.W 8388609 [3,5,7,23,29,47] (.B 9623161 (.W 16777217 [3,5,7,11,31,1447] .L) (.W 16777217 [3,5,7,11,31,1447] .L)))) (.B 6291437 (.W 8388609 [3,47] (.W 16777217 [3,5,1447] .L)) (.W 8388609 [3,5,7,23,29,47] (.W 16777217 [3,5,7,11,31,1447] .L)))))) (.B 2562943 (.W 4194305 [3,5,7,13,41,67,113] (.B 6291437 (.W 8388609 [3,5,47] (.B 9623167 (.W 16777217 [3,5,1447] .L) (.W 16777217 [3,5,1447] .L))) (.W 8388609 [3,5,7,29,47] (.B 9623167 (.B 15377657 (.W 16777217 [3,5,1447] .L) (.W 16777217 [3,5,7,11,31,1447] .L)) (.B 15377657 (.W 16777217 [3,5,1447] .L) (.W 16777217 [3,5,7,11,17,31,1447] .L)))))) (.W 4194305 [3,5,7,13,41,67,113] (.B 6291437 (.W 8388609 [3,47] .L) (.W 8388609 [3,5,7,23,29,47] .L))))))) (by decide +kernel)
private theorem p850 : G l656 l658 524289 := L (.W 1048577 [3,5,7,17] (.W 2097153 [3,7,59,71,1109] (.B 2405791 (.B 2562943 (.B 3145721 (.W 4194305 [3,7,41] (.B 4811581 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,47] .L))) (.W 4194305 [3,5,7,13,41,113] (.B 4811581 (.W 8388609 [3,5,23,29,47] .L) (.W 8388609 [3,5,23,29,47] .L)))) (.B 3145721 (.W 4194305 [3,7,41] (.B 4811581 (.W 8388609 [3,47] .L) (.W 8388609 [3,47] .L))) (.W 4194305 [3,5,7,13,41,113] (.B 4811581 (.W 8388609 [3,5,23,29,47] .L) (.W 8388609 [3,5,23,29,47] .L))))) (.B 2562943 (.B 3145721 (.W 4194305 [3,7,41] (.W 8388609 [3,5,47] .L)) (.W 4194305 [3,5,7,13,41,67,113] (.W 8388609 [3,5,23,29,47] .L))) (.B 3145721 (.W 4194305 [3,7,41] (.W 8388609 [3,47] .L)) (.W 4194305 [3,5,7,13,41,67,113] (.W 8388609 [3,5,23,29,47] .L))))))) (by decide +kernel)
private theorem p851 : G l656 l653 524289 := B 1048573 (by decide) p849 p850
private theorem p852 : G l656 l653 262145 := W [3] (by decide +kernel) p851
private theorem p853 : G l655 l659 262145 := L (.W 524289 [3] (.W 1048577 [3,5,7,17] (.W 2097153 [3,7,59,71,1109] (.B 2405791 (.B 2562943 (.W 4194305 [3,5,7,13,41,113] .L) (.W 4194305 [3,5,7,13,41,113] .L)) (.B 2562943 (.W 4194305 [3,5,7,13,41,67,113] .L) (.W 4194305 [3,5,7,13,41,67,113] .L)))))) (by decide +kernel)
private theorem p854 : G l655 l653 262145 := B 524287 (by decide) p852 p853
private theorem p855 : G l654 l660 262145 := L (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,5,7] (.W 2097153 [3,5,7,13,59,71,1109] (.B 2405791 (.B 2562943 (.W 4194305 [3,7,13,113] (.B 4811581 (.B 6291437 (.W 8388609 [3,5,47,137] .L) (.W 8388609 [3,5,7,17,47,137] .L)) (.B 6291437 (.W 8388609 [3,5,47,137] .L) (.W 8388609 [3,5,7,17,47,137] .L)))) (.W 4194305 [3,5,7,13,113] (.B 4811581 (.B 6291437 (.W 8388609 [3,47,137] .L) (.W 8388609 [3,5,7,17,23,47,137] .L)) (.B 6291437 .L (.W 8388609 [3,5,7,17,23,47,137] .L))))) (.B 2562943 (.W 4194305 [3,7,13,67,113] (.B 6291437 .L (.W 8388609 [3,5,7,17,47,137] .L))) (.W 4194305 [3,5,7,13,67,113] .L))))) (.W 1048577 [3,5,7] (.W 2097153 [3,5,7,13,59,71,1109] (.B 2405791 (.B 2562943 (.B 3145721 (.W 4194305 [3,7] .L) (.W 4194305 [3,5,7,13,113] .L)) (.B 3145721 (.W 4194305 [3,7] .L) (.W 4194305 [3,5,7,13,113] .L))) (.B 2562943 (.B 3145721 (.W 4194305 [3,7] .L) (.W 4194305 [3,5,7,13,67,113] .L)) (.B 3145721 (.W 4194305 [3,7] .L) (.W 4194305 [3,5,7,13,67,113] .L)))))))) (.W 524289 [3] (.W 1048577 [3,5,7] (.W 2097153 [3,5,7,13,59,71,1109] .L)))) (by decide +kernel)
private theorem p856 : G l654 l653 262145 := B 524221 (by decide) p854 p855
private theorem p857 : G l654 l653 131073 := W [3,23,53] (by decide +kernel) p856
private theorem p858 : G l335 l661 131073 := L (.W 262145 [3,23,53] (.B 524287 (.W 524289 [3] (.B 1048447 (.B 1048573 (.W 1048577 [3,5,7] (.B 2096893 (.W 2097153 [3,5,7,59,71,1109] (.B 2405791 (.B 2562943 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,13,113] .L)) (.B 2562943 (.W 4194305 [3,5,7,13,67,113] .L) (.W 4194305 [3,5,7,13,67,113] .L)))) (.W 2097153 [3,5,7,59,71,1109] (.B 2405791 (.B 2562943 (.W 4194305 [3,7,13,113] .L) (.W 4194305 [3,5,7,13,113] .L)) (.B 2562943 (.W 4194305 [3,7,13,67,113] .L) (.W 4194305 [3,5,7,13,67,113] .L)))))) (.W 1048577 [3,5,7] (.B 2096893 (.W 2097153 [3,7,59,71,1109] (.B 2405791 (.B 2562943 (.B 3145721 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7,13,113] .L)) (.B 3145721 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7,13,113] .L))) (.B 2562943 (.B 3145721 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7,13,67,113] .L)) (.B 3145721 .L (.W 4194305 [3,5,7,13,67,113] .L))))) (.W 2097153 [3,7,59,71,1109] .L)))) (.B 1048573 (.W 1048577 [3,5,7] (.W 2097153 [3,5,7,23,59,71,1109] .L)) (.W 1048577 [3,5,7] (.W 2097153 [3,7,23,59,71,1109] .L))))) (.W 524289 [3] (.B 1048447 (.W 1048577 [3,5,7] (.B 2096893 (.W 2097153 [3,7,59,71,1109] .L) (.W 2097153 [3,7,59,71,1109] .L))) (.W 1048577 [3,5,7] (.W 2097153 [3,7,23,59,71,1109] .L)))))) (by decide +kernel)
private theorem p859 : G l335 l653 131073 := B 262111 (by decide) p857 p858
private theorem p860 : G l335 l559 131073 := B 160183 (by decide) p848 p859
private theorem p861 : G l335 l559 65537 := W [3] (by decide +kernel) p860
private theorem p862 : G l335 l333 65537 := B 131071 (by decide) p720 p861
private theorem p863 : G l669 l662 1048577 := L (.W 2097153 [3,5,7,59,71,211,241] (.B 4194271 (.W 4194305 [3,5,7,13,41,113] (.B 4811647 (.B 6291437 (.W 8388609 [3,7,47] (.W 16777217 [3,5,7,37,1447] (.B 33554167 (.W 33554433 [3,19,31] (.W 67108865 [3,5,17,29,47] (.W 134217729 [3,7,11] (.B 164027263 (.W 268435457 [3,5,17,3701] .L) (.W 268435457 [3,5,17,3701] .L))))) (.W 33554433 [3,19,31] (.W 67108865 [3,5,29,47] (.W 134217729 [3,7,11,229] (.B 164027263 (.W 268435457 [3,5,17,3701] .L) (.W 268435457 [3,5,17,3701] .L)))))))) (.W 8388609 [3,5,7,17,29,47] (.W 16777217 [3,5,7,11,31,37,1447] (.B 28869881 (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,5,17,29,47] (.W 134217729 [3,7,13,179] .L))) (.W 33554433 [3,5,31] (.W 67108865 [3,5,29,47] (.W 134217729 [3,7,13,179,229] .L)))) (.B 33554167 (.W 33554433 [3,5,11,13,19,31,97] (.W 67108865 [3,5,13,17,29,31,47,53,7669,10357] (.W 134217729 [3,5,7,11,13,19,23] .L))) (.W 33554433 [3,5,11,13,19,31,97] (.W 67108865 [3,5,13,29,31,47,53,2707,7669,10357] (.W 134217729 [3,5,7,11,13,19,23,41,229] .L)))))))) (.B 6291437 (.W 8388609 [3,7,47] (.W 16777217 [3,5,7,1447] (.B 33554167 (.W 33554433 [3,7,19,31] (.W 67108865 [3,5,7,17,29,47] .L)) (.W 33554433 [3,7,19,31] (.W 67108865 [3,5,7,29,47] .L))))) (.W 8388609 [3,5,7,17,29,47,107] (.B 14434943 (.W 16777217 [3,5,7,1447] (.B 33554167 (.W 33554433 [3,5,31] (.W 67108865 [3,5,17,29,47,239] .L)) (.W 33554433 [3,5,31] (.W 67108865 [3,5,29,47,239] .L)))) (.W 16777217 [3,5,7,11,31,1447] (.B 33554167 (.W 33554433 [3,5,7,11,13,19,31,97,269] (.W 67108865 [3,5,7,13,17,29,47,53,7669,10357] .L)) (.W 33554433 [3,5,7,11,13,19,31,97,269] (.W 67108865 [3,5,7,13,29,47,53,2707,7669,10357] .L))))))))) (.W 4194305 [3,5,7,11,13,41,113] (.B 4811647 (.B 6291437 (.W 8388609 [3,47] (.W 16777217 [3,5,7,37,71,1447] (.W 33554433 [3,19,31] (.B 67108351 (.W 67108865 [3,5,29,47] .L) (.W 67108865 [3,5,29,47] .L))))) (.W 8388609 [3,5,7,17,29,47,1873] (.W 16777217 [3,5,7,11,31,37,71,1447] (.B 28869881 (.W 33554433 [3,5,31] (.B 67108351 (.W 67108865 [3,5,29,47] .L) (.W 67108865 [3,5,29,47] .L))) (.W 33554433 [3,5,11,13,19,31,97,233] (.B 67108351 (.W 67108865 [3,5,13,29,31,47,53,7669,10357] .L) (.W 67108865 [3,5,13,29,31,47,53,97,7669,10357] .L))))))) (.B 6291437 (.W 8388609 [3,47] (.W 16777217 [3,5,7,71,1447] (.W 33554433 [3,7,19,31] .L))) (.W 8388609 [3,5,7,17,29,47,107,1873] (.B 14434943 (.W 16777217 [3,5,7,71,1447] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,5,7,11,31,71,1447] (.W 33554433 [3,5,7,11,13,19,31,97,233,269] .L))))))))) (by decide +kernel)
private theorem p864 : G l668 l670 1048577 := L (.W 2097153 [3,5,7,59,71,211,241] (.B 3844391 (.B 4194271 (.W 4194305 [3,7,41] (.B 4811647 (.W 8388609 [3,7,47] (.B 15377563 (.W 16777217 [3,5,37,1447] (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L))) (.W 16777217 [3,5,37,1447] (.B 33554167 (.W 33554433 [3,5,31] .L) (.W 33554433 [3,5,31] .L))))) (.W 8388609 [3,7,47] (.B 15377563 (.W 16777217 [3,5,1447] (.B 33554167 (.W 33554433 [3,5,7,31] .L) (.W 33554433 [3,5,7,31] .L))) (.W 16777217 [3,5,1447] .L))))) (.W 4194305 [3,7,41] (.B 4811647 (.W 8388609 [3,7,47] (.B 15377563 (.W 16777217 [3,5,37,71,1447] (.W 33554433 [3,5,31] .L)) (.W 16777217 [3,5,37,71,1447] .L))) (.W 8388609 [3,7,47] (.B 15377563 (.W 16777217 [3,5,71,1447] .L) (.W 16777217 [3,5,71,1447] .L)))))) (.B 4194271 (.W 4194305 [3,5,7,13,41,113] (.B 4811647 (.B 6291437 (.W 8388609 [3,5,7,47] (.W 16777217 [3,5,37,1447] (.B 33554167 (.W 33554433 [3,19,31,79] .L) (.W 33554433 [3,19,31,79] .L)))) (.W 8388609 [3,5,7,29,47,131] (.B 15377567 (.W 16777217 [3,5,37,1447] .L) (.W 16777217 [3,5,7,11,31,37,1447] (.B 28869881 .L (.B 33554167 (.W 33554433 [3,5,11,13,19,31,79] .L) (.W 33554433 [3,5,11,13,19,31,79] .L))))))) (.B 6291437 (.W 8388609 [3,5,7,47] (.W 16777217 [3,5,1447] .L)) (.W 8388609 [3,5,7,29,47,107,131] (.B 14434943 (.W 16777217 [3,5,1447] .L) (.B 15377567 (.W 16777217 [3,5,1447] .L) (.W 16777217 [3,5,7,11,31,1447] .L))))))) (.W 4194305 [3,5,7,11,13,41,113] (.B 4811647 (.B 6291437 (.W 8388609 [3,5,47] (.W 16777217 [3,5,37,71,1447] .L)) (.W 8388609 [3,5,7,29,47,131,1873] (.B 15377567 (.W 16777217 [3,5,37,71,1447] .L) (.W 16777217 [3,5,7,11,31,37,71,1447] .L)))) (.B 6291437 (.W 8388609 [3,5,47] (.W 16777217 [3,5,71,1447] .L)) (.W 8388609 [3,5,7,29,47,107,131,1873] (.B 14434943 (.W 16777217 [3,5,71,1447] .L) (.B 15377567 (.W 16777217 [3,5,71,1447] .L) (.W 16777217 [3,5,7,11,31,71,1447] .L)))))))))) (by decide +kernel)
private theorem p865 : G l668 l662 1048577 := B 1281463 (by decide) p863 p864
private theorem p866 : G l668 l662 524289 := W [3,5,13,17] (by decide +kernel) p865
private theorem p867 : G l672 l671 1048577 := L (.W 2097153 [3,7,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7,41] (.B 4811647 (.W 8388609 [3,7,47] (.W 16777217 [3,5,7,19,37,1447] (.B 33554167 (.W 33554433 [3,31] .L) (.W 33554433 [3,31] .L)))) (.W 8388609 [3,7,47] (.W 16777217 [3,5,7,19,1447] .L)))) (.W 4194305 [3,5,7,41] (.B 4811647 (.W 8388609 [3,47] (.W 16777217 [3,5,7,19,37,71,1447] .L)) (.W 8388609 [3,47] (.W 16777217 [3,5,7,19,71,1447] .L))))) (.B 4194271 (.W 4194305 [3,5,7,13,41,113] (.B 4811647 (.W 8388609 [3,5,7,17,23,29,47] (.B 16777183 (.W 16777217 [3,5,7,11,31,37,1447] .L) (.W 16777217 [3,5,7,11,31,37,47,1447] .L))) (.W 8388609 [3,5,7,17,23,29,47,107] (.B 14434943 (.B 16777183 (.W 16777217 [3,5,7,1447] .L) (.W 16777217 [3,5,7,1447] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,31,1447] .L) (.W 16777217 [3,5,7,11,31,47,1447] .L)))))) (.W 4194305 [3,5,7,11,13,41,113] (.B 4811647 (.W 8388609 [3,5,17,23,29,47,1873] (.B 16777183 (.W 16777217 [3,5,7,11,31,37,71,1447] .L) (.W 16777217 [3,5,7,11,31,37,47,71,1447] .L))) (.W 8388609 [3,5,17,23,29,47,107,1873] (.B 14434943 (.B 16777183 (.W 16777217 [3,5,7,71,1447] .L) (.W 16777217 [3,5,7,71,1447] .L)) (.B 16777183 (.W 16777217 [3,5,7,11,31,71,1447] .L) (.W 16777217 [3,5,7,11,31,47,71,1447] .L))))))))) (by decide +kernel)
private theorem p868 : G l667 l673 1048577 := L (.W 2097153 [3,5,7,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,7,41] (.B 4811647 (.W 8388609 [3,5,7,47] (.W 16777217 [3,5,19,37,1447] .L)) (.W 8388609 [3,5,7,47] (.W 16777217 [3,5,19,1447] .L)))) (.W 4194305 [3,7,41] (.B 4811647 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,47] .L)))) (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7,41] (.B 4811647 (.W 8388609 [3,7,47] (.B 15377563 (.B 16777183 (.W 16777217 [3,5,37,1447] .L) (.W 16777217 [3,5,37,1447] .L)) (.B 16777183 (.W 16777217 [3,5,37,1447] .L) (.W 16777217 [3,5,37,1447] .L)))) (.W 8388609 [3,7,47] .L))) (.W 4194305 [3,5,7,41] (.B 4811647 (.W 8388609 [3,47] .L) (.W 8388609 [3,47] .L)))) (.B 4194271 (.W 4194305 [3,5,7,13,41,113] (.B 4811647 (.W 8388609 [3,5,7,23,29,47,131] (.B 15377567 .L (.B 16777183 (.W 16777217 [3,5,7,11,31,37,1447] .L) (.W 16777217 [3,5,7,11,31,37,47,1447] .L)))) (.W 8388609 [3,5,7,23,29,47,107,131] .L))) (.W 4194305 [3,5,7,11,13,41,113] (.B 4811647 (.W 8388609 [3,5,23,29,47,131,1873] .L) (.W 8388609 [3,5,23,29,47,107,131,1873] .L))))))) (by decide +kernel)
private theorem p869 : G l667 l671 1048577 := B 1281463 (by decide) p867 p868
private theorem p870 : G l667 l671 524289 := W [3,5,13,17] (by decide +kernel) p869
private theorem p871 : G l667 l662 524289 := B 1048573 (by decide) p866 p870
private theorem p872 : G l667 l662 262145 := W [3,5,7] (by decide +kernel) p871
private theorem p873 : G l666 l674 262145 := L (.W 524289 [3,5,7] (.W 1048577 [3,5,13,17] (.B 1281463 (.W 2097153 [3,7,59,71,211,241] (.B 4194271 (.W 4194305 [3,5,7,13,41,113] (.B 4811647 (.W 8388609 [3,5,7,17,29,47] .L) (.W 8388609 [3,5,7,17,29,47,107] .L))) (.W 4194305 [3,5,7,11,13,41,113] (.B 4811647 (.W 8388609 [3,5,17,29,47,1873] .L) (.W 8388609 [3,5,17,29,47,107,1873] .L))))) (.W 2097153 [3,5,7,59,71,211,241] (.B 3844391 (.B 4194271 (.W 4194305 [3,7,41] .L) (.W 4194305 [3,7,41] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,41,113] .L) (.W 4194305 [3,5,7,11,13,41,113] .L))))))) (by decide +kernel)
private theorem p874 : G l666 l662 262145 := B 524287 (by decide) p872 p873
private theorem p875 : G l677 l675 524289 := L (.W 1048577 [3,5,13] (.B 1281463 (.W 2097153 [3,5,7,13,59,71,211,241] (.B 4194271 (.W 4194305 [3,5,7,13,113] (.B 4811647 (.B 6291437 (.W 8388609 [3,7,47,137] .L) (.W 8388609 [3,5,7,17,47,137] .L)) (.B 6291437 (.W 8388609 [3,7,47,137] .L) (.W 8388609 [3,5,7,17,47,107,137] .L)))) (.W 4194305 [3,5,7,11,13,113] (.B 4811647 (.B 6291437 (.W 8388609 [3,47,137] .L) (.W 8388609 [3,5,7,17,47,137,1873] .L)) (.B 6291437 (.W 8388609 [3,47,137] .L) (.W 8388609 [3,5,7,17,47,107,137,1873] .L)))))) (.W 2097153 [3,5,7,13,59,71,211,241] (.B 3844391 (.B 4194271 (.W 4194305 [3,7] (.B 4811647 (.W 8388609 [3,7,47,137] .L) (.W 8388609 [3,7,47,137] .L))) (.W 4194305 [3,7] (.B 4811647 (.W 8388609 [3,7,47,137] .L) (.W 8388609 [3,7,47,137] .L)))) (.B 4194271 (.W 4194305 [3,5,7,13,113] (.B 4811647 (.B 6291437 (.W 8388609 [3,5,7,47,137] .L) (.W 8388609 [3,5,7,17,47,131,137] .L)) (.B 6291437 (.W 8388609 [3,5,7,47,137] .L) (.W 8388609 [3,5,7,17,47,107,131,137] .L)))) (.W 4194305 [3,5,7,11,13,113] (.B 4811647 (.B 6291437 (.W 8388609 [3,5,47,137] .L) (.W 8388609 [3,5,7,17,47,131,137,1873] .L)) (.B 6291437 (.W 8388609 [3,5,47,137] .L) (.W 8388609 [3,5,7,17,47,107,131,137,1873] .L))))))))) (by decide +kernel)
private theorem p876 : G l676 l678 524289 := L (.W 1048577 [3,5,13] (.B 1281463 (.W 2097153 [3,5,7,13,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] (.B 4811647 (.W 8388609 [3,7,47,137] .L) (.W 8388609 [3,7,47,137] .L))) (.W 4194305 [3,5,7] (.B 4811647 (.W 8388609 [3,47,137] .L) (.W 8388609 [3,47,137] .L)))) (.B 4194271 (.W 4194305 [3,5,7,13,113] (.B 4811647 (.W 8388609 [3,5,7,17,23,47,137] .L) (.W 8388609 [3,5,7,17,23,47,107,137] .L))) (.W 4194305 [3,5,7,11,13,113] (.B 4811647 (.W 8388609 [3,5,17,23,47,137,1873] .L) (.W 8388609 [3,5,17,23,47,107,137,1873] .L)))))) (.W 2097153 [3,5,7,13,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,7] (.B 4811647 (.W 8388609 [3,5,7,47,137] .L) (.W 8388609 [3,5,7,47,137] .L))) (.W 4194305 [3,7] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,113] (.B 4811647 (.W 8388609 [3,5,7,17,23,47,131,137] .L) (.W 8388609 [3,5,7,17,23,47,107,131,137] .L))) (.W 4194305 [3,5,7,11,13,113] .L))))))) (by decide +kernel)
private theorem p877 : G l676 l675 524289 := B 1048573 (by decide) p875 p876
private theorem p878 : G l676 l675 262145 := W [3,5,7] (by decide +kernel) p877
private theorem p879 : G l665 l679 262145 := L (.W 524289 [3,5,7] (.W 1048577 [3,5,13] (.B 1281463 (.W 2097153 [3,5,7,13,59,71,211,241] (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L))) (.W 2097153 [3,5,7,13,59,71,211,241] (.B 3844391 (.B 4194271 (.W 4194305 [3,7] .L) (.W 4194305 [3,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L))))))) (by decide +kernel)
private theorem p880 : G l665 l675 262145 := B 524287 (by decide) p878 p879
private theorem p881 : G l665 l662 262145 := B 524221 (by decide) p874 p880
private theorem p882 : G l665 l662 131073 := W [3,11,23] (by decide +kernel) p881
private theorem p883 : G l682 l680 524289 := L (.B 1048573 (.W 1048577 [3,5,13] (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,59,71,211,241] (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L))) (.W 2097153 [3,5,7,59,71,211,241] (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L)))) (.B 2096893 (.W 2097153 [3,5,7,59,71,211,241] (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L)))) (.W 2097153 [3,5,7,59,71,211,241] (.B 3844391 (.B 4194271 (.W 4194305 [3,7] .L) (.W 4194305 [3,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L))))))) (.W 1048577 [3,5,13] (.B 1281463 (.B 2096893 (.W 2097153 [3,7,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L)))) (.W 2097153 [3,7,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L))))) (.B 2096893 (.W 2097153 [3,5,7,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L))))) (.W 2097153 [3,5,7,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,7] .L) (.W 4194305 [3,7] .L)) (.B 3844391 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,11,13,113] .L))))))))) (by decide +kernel)
private theorem p884 : G l681 l683 524289 := L (.B 1048573 (.W 1048577 [3,5,13] (.B 1281463 (.W 2097153 [3,5,7,23,59,71,211,241] (.B 4194271 (.W 4194305 [3,5,7,13,61,113] .L) (.W 4194305 [3,5,7,11,13,61,113] .L))) (.W 2097153 [3,5,7,23,59,71,211,241] (.B 3844391 (.B 4194271 (.W 4194305 [3,7] .L) (.W 4194305 [3,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,61,113] .L) (.W 4194305 [3,5,7,11,13,61,113] .L)))))) (.W 1048577 [3,5,13] (.B 1281463 (.W 2097153 [3,7,23,59,71,211,241] (.B 3145721 (.B 4194271 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,61,113] .L) (.W 4194305 [3,5,7,11,13,61,113] .L)))) (.W 2097153 [3,5,7,23,59,71,211,241] (.B 3145721 .L (.B 3844391 .L (.B 4194271 (.W 4194305 [3,5,7,13,61,113] .L) (.W 4194305 [3,5,7,11,13,61,113] .L)))))))) (by decide +kernel)
private theorem p885 : G l681 l680 524289 := B 1048447 (by decide) p883 p884
private theorem p886 : G l681 l680 262145 := W [3,5,7] (by decide +kernel) p885
private theorem p887 : G l664 l684 262145 := L (.W 524289 [3,5,7] (.B 1048447 (.W 1048577 [3,5,13] (.B 1281463 (.B 2096893 (.W 2097153 [3,7,59,71,211,241] .L) (.W 2097153 [3,7,59,71,211,241] .L)) (.B 2096893 (.W 2097153 [3,5,7,59,71,211,241] .L) (.W 2097153 [3,5,7,59,71,211,241] .L)))) (.W 1048577 [3,5,13] (.B 1281463 (.W 2097153 [3,7,23,59,71,211,241] .L) (.W 2097153 [3,5,7,23,59,71,211,241] .L))))) (by decide +kernel)
private theorem p888 : G l664 l680 262145 := B 524287 (by decide) p886 p887
private theorem p889 : G l664 l680 131073 := W [3,11,23] (by decide +kernel) p888
private theorem p890 : G l664 l662 131073 := B 262111 (by decide) p882 p889
private theorem p891 : G l663 l685 131073 := L (.B 262111 (.W 262145 [3,11,23] (.B 524221 (.B 524287 (.W 524289 [3,7] (.B 1048573 (.W 1048577 [3,5,13,17] (.W 2097153 [3,5,7,59,71,211,241] (.B 2562943 (.B 4194271 (.W 4194305 [3,5,7,13,41,113] .L) (.W 4194305 [3,5,7,11,13,41,113] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,41,113] .L) (.W 4194305 [3,5,7,11,13,41,113] .L))))) (.W 1048577 [3,5,13,17] (.W 2097153 [3,7,59,71,211,241] .L)))) (.W 524289 [3,7] (.W 1048577 [3,5,13,17] (.W 2097153 [3,7,59,71,211,241] .L)))) (.B 524287 (.W 524289 [3,7] (.B 1048573 (.W 1048577 [3,5,13] (.W 2097153 [3,5,7,13,59,71,211,241] .L)) (.W 1048577 [3,5,13] (.W 2097153 [3,5,7,13,59,71,211,241] .L)))) (.W 524289 [3,7] (.W 1048577 [3,5,13] (.W 2097153 [3,5,7,13,59,71,211,241] .L)))))) (.W 262145 [3,11,23] (.B 524287 (.W 524289 [3,7] (.B 1048447 (.B 1048573 (.W 1048577 [3,5,13] (.B 2096893 (.W 2097153 [3,5,7,59,71,211,241] .L) (.W 2097153 [3,5,7,59,71,211,241] .L))) (.W 1048577 [3,5,13] (.B 2096893 (.W 2097153 [3,7,59,71,211,241] .L) (.W 2097153 [3,7,59,71,211,241] .L)))) (.B 1048573 (.W 1048577 [3,5,13] (.W 2097153 [3,5,7,23,59,71,211,241] .L)) (.W 1048577 [3,5,13] (.W 2097153 [3,7,23,59,71,211,241] .L))))) (.W 524289 [3,7] (.B 1048447 (.W 1048577 [3,5,13] .L) (.W 1048577 [3,5,13] .L)))))) (by decide +kernel)
private theorem p892 : G l663 l662 131073 := B 160183 (by decide) p890 p891
private theorem p893 : G l663 l662 65537 := W [3] (by decide +kernel) p892
private theorem p894 : G l687 l686 131073 := L (.B 262111 (.W 262145 [3,23] (.B 524221 (.B 524287 (.W 524289 [3,5,7] (.B 1048573 (.W 1048577 [3,5,17] (.B 1281463 (.W 2097153 [3,5,7,59,71,211,241] .L) (.W 2097153 [3,5,7,59,71,211,241] .L))) (.W 1048577 [3,5,17] (.B 1281463 (.W 2097153 [3,7,59,71,211,241] .L) (.W 2097153 [3,5,7,59,71,211,241] .L))))) (.W 524289 [3,5,7] (.W 1048577 [3,5,17] (.B 1281463 (.W 2097153 [3,7,59,71,211,241] .L) (.W 2097153 [3,5,7,59,71,211,241] .L))))) (.B 524287 (.W 524289 [3,5,7] (.B 1048573 (.W 1048577 [3,5] (.B 1281463 (.W 2097153 [3,5,7,13,59,71,211,241] .L) (.W 2097153 [3,5,7,13,59,71,211,241] .L))) (.W 1048577 [3,5] (.B 1281463 (.W 2097153 [3,5,7,13,59,71,211,241] .L) (.W 2097153 [3,5,7,13,59,71,211,241] .L))))) (.W 524289 [3,5,7] (.W 1048577 [3,5] .L))))) (.W 262145 [3,23] (.B 524287 (.W 524289 [3,5,7] (.B 1048447 (.B 1048573 (.W 1048577 [3,5] (.B 1281463 (.B 2096893 (.W 2097153 [3,5,7,59,71,211,241] .L) (.W 2097153 [3,5,7,59,71,211,241] .L)) (.B 2096893 (.W 2097153 [3,5,7,59,71,211,241] .L) (.W 2097153 [3,5,7,59,71,211,241] .L)))) (.W 1048577 [3,5] (.B 1281463 (.B 2096893 (.W 2097153 [3,7,59,71,211,241] .L) (.W 2097153 [3,7,59,71,211,241] .L)) (.B 2096893 (.W 2097153 [3,5,7,59,71,211,241] .L) (.W 2097153 [3,5,7,59,71,211,241] .L))))) (.B 1048573 (.W 1048577 [3,5] (.B 1281463 (.W 2097153 [3,5,7,23,59,71,211,241] .L) (.W 2097153 [3,5,7,23,59,71,211,241] .L))) (.W 1048577 [3,5] .L)))) (.W 524289 [3,5,7] (.B 1048447 (.W 1048577 [3,5] .L) (.W 1048577 [3,5] .L)))))) (by decide +kernel)
private theorem p895 : G l334 l688 131073 := L (.B 262111 (.W 262145 [3,23] (.B 524221 (.B 524287 (.W 524289 [3,7] (.B 1048573 (.W 1048577 [3,5,17] .L) (.W 1048577 [3,5,17] .L))) (.W 524289 [3,7] (.W 1048577 [3,5,17] .L))) (.B 524287 (.W 524289 [3,7] (.B 1048573 (.W 1048577 [3,5] .L) (.W 1048577 [3,5] .L))) (.W 524289 [3,7] (.W 1048577 [3,5] .L))))) (.W 262145 [3,23] (.B 524287 (.W 524289 [3,7] (.B 1048447 (.B 1048573 (.W 1048577 [3,5] .L) (.W 1048577 [3,5] .L)) (.B 1048573 (.W 1048577 [3,5] .L) (.W 1048577 [3,5] .L)))) (.W 524289 [3,7] (.B 1048447 (.W 1048577 [3,5] .L) (.W 1048577 [3,5] .L)))))) (by decide +kernel)
private theorem p896 : G l334 l686 131073 := B 160183 (by decide) p894 p895
private theorem p897 : G l334 l686 65537 := W [3] (by decide +kernel) p896
private theorem p898 : G l334 l662 65537 := B 131071 (by decide) p893 p897
private theorem p899 : G l334 l333 65537 := B 75181 (by decide) p862 p898
private theorem p900 : G l334 l333 32769 := W [3,5,7] (by decide +kernel) p899
private theorem p901 : G l191 l689 32769 := L (.W 65537 [3,5,7] (.B 131071 (.W 131073 [3,5,7] (.B 160183 (.B 262111 (.W 262145 [3,5,7,11,23] (.B 524221 (.B 524287 (.W 524289 [3,5,11,47] (.B 1048573 (.W 1048577 [3,5,13,17,29] .L) (.W 1048577 [3,5,13,17,29] .L))) (.W 524289 [3,5,11,47] (.W 1048577 [3,5,13,17,29] .L))) (.B 524287 (.W 524289 [3,5,11,47] (.B 1048573 (.W 1048577 [3,5,13,17,29] .L) (.W 1048577 [3,5,13,17,29] .L))) (.W 524289 [3,5,11,47] (.W 1048577 [3,5,13,17,29] .L))))) (.W 262145 [3,5,7,11,23] (.B 524287 (.W 524289 [3,5,11,47] (.B 1048447 (.B 1048573 (.W 1048577 [3,5,13,17,29] .L) (.W 1048577 [3,5,13,17,29] .L)) (.B 1048573 (.W 1048577 [3,5,11,13,17,29] .L) (.W 1048577 [3,5,11,13,17,29] .L)))) (.W 524289 [3,5,11,47] .L)))) (.B 262111 (.W 262145 [3,5,7,11,23] (.B 524221 (.B 524287 (.W 524289 [3,11,47] (.B 1048573 (.W 1048577 [3,5,13,17,29] .L) (.W 1048577 [3,5,13,17,29] .L))) (.W 524289 [3,11,47] .L)) (.B 524287 (.W 524289 [3,11,47] (.B 1048573 (.W 1048577 [3,5,13,17,29] .L) (.W 1048577 [3,5,13,17,29] .L))) (.W 524289 [3,11,47] .L)))) (.W 262145 [3,5,7,11,23] (.B 524287 (.W 524289 [3,11,47] .L) (.W 524289 [3,11,47] .L)))))) (.W 131073 [3,5,7] (.B 160183 (.B 262111 (.W 262145 [3,5,7,23] (.B 524221 (.B 524287 (.W 524289 [3,5,11,47] .L) (.W 524289 [3,5,11,47] .L)) (.B 524287 (.W 524289 [3,5,11,47] .L) (.W 524289 [3,5,11,47] .L)))) (.W 262145 [3,5,7,23] (.B 524287 (.W 524289 [3,5,11,47] .L) (.W 524289 [3,5,11,47] .L)))) (.B 262111 (.W 262145 [3,5,7,23] (.B 524221 (.B 524287 (.W 524289 [3,11,47] .L) (.W 524289 [3,11,47] .L)) (.B 524287 (.W 524289 [3,11,47] .L) (.W 524289 [3,11,47] .L)))) (.W 262145 [3,5,7,23] (.B 524287 (.W 524289 [3,11,47] .L) (.W 524289 [3,11,47] .L)))))))) (by decide +kernel)
private theorem p902 : G l191 l333 32769 := B 37591 (by decide) p900 p901
private theorem p903 : G l191 l190 32769 := B 36037 (by decide) p430 p902
private theorem p904 : G l191 l190 16385 := W [3,7,19] (by decide +kernel) p903
private theorem p905 : G l40 l690 16385 := L (.W 32769 [3,7,19] (.B 36037 (.W 65537 [3,7] (.B 72073 (.B 131071 (.W 131073 [3,5] (.B 262111 (.W 262145 [3,5,11] (.B 524221 (.B 524287 (.W 524289 [3,7] .L) (.W 524289 [3,7] .L)) (.B 524287 (.W 524289 [3,7] .L) (.W 524289 [3,7] .L)))) (.W 262145 [3,5,11] (.B 524287 (.W 524289 [3,7] .L) (.W 524289 [3,7] .L))))) (.W 131073 [3,5] (.B 262111 (.W 262145 [3,5] .L) (.W 262145 [3,5] .L)))) (.B 131071 (.W 131073 [3,5] (.B 262111 (.W 262145 [3,5,11] .L) (.W 262145 [3,5,11] .L))) (.W 131073 [3,5] (.B 262111 (.W 262145 [3,5] .L) (.W 262145 [3,5] .L)))))) (.B 37591 (.W 65537 [3,5,7] (.B 75181 (.B 131071 (.W 131073 [3,5] (.B 262111 (.W 262145 [3,11,23,53] (.B 524221 (.B 524287 (.W 524289 [3,7] .L) (.W 524289 [3,7] .L)) (.B 524287 (.W 524289 [3,7] .L) (.W 524289 [3,7] .L)))) (.W 262145 [3,11,23,53] (.B 524287 (.W 524289 [3,7] .L) (.W 524289 [3,7] .L))))) (.W 131073 [3,5] (.B 262111 (.W 262145 [3,23,53] .L) (.W 262145 [3,23,53] .L)))) (.B 131071 (.W 131073 [3,5] (.B 262111 (.W 262145 [3,11,23] .L) (.W 262145 [3,11,23] .L))) (.W 131073 [3,5] (.B 262111 (.W 262145 [3,23] .L) (.W 262145 [3,23] .L)))))) (.W 65537 [3,5,7] (.B 131071 (.W 131073 [3,5,7] (.B 185221 (.B 262111 (.W 262145 [3,5,11,23] .L) (.W 262145 [3,5,11,23] .L)) (.B 262111 (.W 262145 [3,5,7,11,23] .L) (.W 262145 [3,5,7,11,23] .L)))) (.W 131073 [3,5,7] (.B 185221 (.B 262111 (.W 262145 [3,5,23] .L) (.W 262145 [3,5,23] .L)) (.B 262111 (.W 262145 [3,5,7,23] .L) (.W 262145 [3,5,7,23] .L))))))))) (by decide +kernel)
private theorem p906 : G l40 l190 16385 := B 20023 (by decide) p904 p905
private theorem p907 : G l40 l190 8193 := W [3,5] (by decide +kernel) p906
private theorem p908 : G l40 l132 8193 := B 16381 (by decide) p242 p907
private theorem p909 : G l40 l42 8193 := B 15583 (by decide) p163 p908
private theorem p910 : G l40 l34 8193 := B 9397 (by decide) p41 p909
private theorem p911 : G l40 l34 4097 := W [3,5] (by decide +kernel) p910
private theorem p912 : G l694 l691 16385 := L .U (by decide +kernel)
private theorem p913 : G l697 l695 65537 := L .U (by decide +kernel)
private theorem p914 : G l699 l698 131073 := L .U (by decide +kernel)
private theorem p915 : G l702 l700 524289 := L .U (by decide +kernel)
private theorem p916 : G l704 l703 1048577 := L .U (by decide +kernel)
private theorem p917 : G l706 l705 2097153 := L .U (by decide +kernel)
private theorem p918 : G l708 l707 2097153 := L .U (by decide +kernel)
private theorem p919 : G l710 l709 4194305 := L .U (by decide +kernel)
private theorem p920 : G l712 l711 8388609 := L (.B 16777183 .U (.W 16777217 [3,5] (.W 33554433 [3,5,31] (.B 41007103 (.W 67108865 [3,5,251] (.W 134217729 [3,5,7,31] (.W 268435457 [3,7] (.W 536870913 [3,5,233,307] .L)))) (.W 67108865 [3,5,251] (.W 134217729 [3,7,31] (.W 268435457 [3,5,7] .L))))))) (by decide +kernel)
private theorem p921 : G l714 l713 8388609 := L (.B 16777183 (.W 16777217 [3,5] (.W 33554433 [3,5,31,139] (.B 41007103 .U (.B 57735163 .U (.W 67108865 [3] (.W 134217729 [3,5,7,19] (.W 268435457 [3,5] (.W 536870913 [3,5,7,233] (.W 1073741825 [3,7,19,23] (.B 2147483647 (.W 2147483649 [3,5,17] (.B 2496147271 (.W 4294967297 [3,5,9241] .L) (.W 4294967297 [3,5,9241] .L))) (.W 2147483649 [3,5,17] (.B 2496147271 (.W 4294967297 [3,5] .L) (.W 4294967297 [3,5] .L))))))))))))) (.W 16777217 [3,5] (.W 33554433 [3,31,139] (.B 41007103 (.B 57735163 (.W 67108865 [3,5] (.W 134217729 [3,5,7] (.W 268435457 [3,7] (.W 536870913 [3,7,13,233,307] (.W 1073741825 [3,5] .L))))) (.W 67108865 [3,5] (.W 134217729 [3,5,7] (.W 268435457 [3,5,7] (.W 536870913 [3,7,233,307] .L))))) (.B 57735163 (.W 67108865 [3,5] (.W 134217729 [3,5,7] (.W 268435457 [3,5,7] .L))) (.W 67108865 [3,5] (.W 134217729 [3,5,7] (.W 268435457 [3,5,7] .L)))))))) (by decide +kernel)
private theorem p922 : G l701 l715 8388609 := L (.B 16777183 (.W 16777217 [3,5,7,11] (.B 23935487 (.W 33554433 [3,5,31] (.B 41007103 (.W 67108865 [3] (.W 134217729 [5,7,19,31] (.W 268435457 [3] (.B 382967791 (.W 536870913 [5,233,307] (.W 1073741825 [3,19] (.B 2147483647 (.W 2147483649 [3,5,13,17] (.W 4294967297 [3,53,9241] .L)) (.W 2147483649 [3,5,13,17] (.W 4294967297 [3,53] .L))))) (.W 536870913 [5,233,307] (.W 1073741825 [3] (.B 2147483647 (.W 2147483649 [5,13,17,1801] .L) (.W 2147483649 [5,13,17,1801] .L)))))))) (.W 67108865 [3] (.W 134217729 [3,7,19,31] (.W 268435457 [3,5] (.B 382967791 (.W 536870913 [3,5,13,233] .L) (.W 536870913 [3,5,13,233] .L))))))) (.B 30755327 (.W 33554433 [5,31,139] (.W 67108865 [3] (.B 123021307 (.W 134217729 [5,7,19,31] (.W 268435457 [3,239] (.W 536870913 [3,5,7,233,313] .L))) (.W 134217729 [5,7,19,31] (.W 268435457 [3] (.W 536870913 [5,7,11,233,313] .L)))))) (.W 33554433 [3,5,19,31,139,3391] (.B 41007103 (.W 67108865 [3,5,7,7669] (.B 100663097 (.W 134217729 [5,7,31] (.W 268435457 [3] (.W 536870913 [5,7,43,233,307,313] .L))) (.W 134217729 [5,7,19,31,43] (.B 246042617 (.W 268435457 [3] .L) (.W 268435457 [3,5,13,1223] (.B 382967807 .L (.W 536870913 [5,7,47,233,307,313,2551] .L))))))) (.W 67108865 [3,5,7,7669] (.B 100663097 (.W 134217729 [3,5,7,31] (.W 268435457 [3,5] .L)) (.W 134217729 [3,5,7,19,31,43] (.W 268435457 [3,5,13,839,1223] .L))))))))) (.W 16777217 [3,5,7,11,47] (.B 23935487 (.W 33554433 [3,5,31] (.B 41007103 (.W 67108865 [3,5] (.W 134217729 [3,5,7,31] (.W 268435457 [3,7] .L))) (.W 67108865 [3,5] (.W 134217729 [3,7,31] .L)))) (.B 30755327 (.W 33554433 [3,5,31,139] (.W 67108865 [3,5] (.B 123021307 (.W 134217729 [3,5,7,31] .L) (.W 134217729 [3,5,7,31] .L)))) (.W 33554433 [3,5,19,31,139,3391] (.B 41007103 (.W 67108865 [3,5,7,19,7669] (.W 134217729 [3,5,7,17,31,43] .L)) (.W 67108865 [3,5,7,19,7669] (.W 134217729 [3,5,7,17,31,43] .L)))))))) (by decide +kernel)
private theorem p923 : G l701 l713 8388609 := B 14433791 (by decide) p921 p922
private theorem p924 : G l701 l711 8388609 := B 11967743 (by decide) p920 p923
private theorem p925 : G l701 l711 4194305 := W [3,5,23,47,1609] (by decide +kernel) p924
private theorem p926 : G l701 l709 4194305 := B 4811263 (by decide) p919 p925
private theorem p927 : G l701 l709 2097153 := W [3,5,13,23] (by decide +kernel) p926
private theorem p928 : G l701 l707 2097153 := B 3145721 (by decide) p918 p927
private theorem p929 : G l701 l705 2097153 := B 2562943 (by decide) p917 p928
private theorem p930 : G l701 l705 1048577 := W [3,5,7,11,71,521] (by decide +kernel) p929
private theorem p931 : G l701 l703 1048577 := B 1994623 (by decide) p916 p930
private theorem p932 : G l701 l703 524289 := W [3,5] (by decide +kernel) p931
private theorem p933 : G l701 l700 524289 := B 1048573 (by decide) p915 p932
private theorem p934 : G l701 l700 262145 := W [3,5,13] (by decide +kernel) p933
private theorem p935 : G l696 l716 262145 := L (.W 524289 [3,5,13] (.W 1048577 [3,5] (.B 1994623 (.W 2097153 [3,5,7,71,521] (.B 2562943 (.W 4194305 [3,5,13,23] (.B 4811263 (.W 8388609 [3,5,47] (.B 15377657 (.W 16777217 [3,5,7] .L) (.W 16777217 [3,5,7,11,59] .L))) (.W 8388609 [3,5,47] (.B 14433791 (.W 16777217 [3,7] .L) (.B 15377657 (.W 16777217 [3,7] .L) (.W 16777217 [3,7,11,59] .L)))))) (.W 4194305 [3,5,13,23] (.B 4811263 (.W 8388609 [3,5,23,47] (.W 16777217 [3,5,7,11,59] .L)) (.W 8388609 [3,5,23,47] .L))))) (.W 2097153 [3,5,7,11,71,521] (.B 2562943 (.W 4194305 [3,5,13,23] (.B 4811263 (.W 8388609 [5,47,1609] .L) (.W 8388609 [5,47,1609] .L))) (.W 4194305 [3,5,13,23] (.B 4811263 (.W 8388609 [3,5,23,47,1609] .L) (.W 8388609 [3,5,23,47,1609] .L)))))))) (by decide +kernel)
private theorem p936 : G l696 l700 262145 := B 524287 (by decide) p934 p935
private theorem p937 : G l696 l700 131073 := W [3] (by decide +kernel) p936
private theorem p938 : G l696 l698 131073 := B 160183 (by decide) p914 p937
private theorem p939 : G l696 l698 65537 := W [3,5,7] (by decide +kernel) p938
private theorem p940 : G l696 l695 65537 := B 131071 (by decide) p913 p939
private theorem p941 : G l696 l695 32769 := W [3,5] (by decide +kernel) p940
private theorem p942 : G l696 l695 16385 := W [5,7] (by decide +kernel) p941
private theorem p943 : G l693 l717 16385 := L (.W 32769 [5,7] (.W 65537 [3] (.B 131071 (.W 131073 [5,7] (.W 262145 [3,11] (.B 524287 (.W 524289 [3,5,7,13] .L) (.W 524289 [3,5,7,13] .L)))) (.W 131073 [5,7] (.W 262145 [3] .L))))) (by decide +kernel)
private theorem p944 : G l693 l695 16385 := B 20023 (by decide) p942 p943
private theorem p945 : G l693 l691 16385 := B 18793 (by decide) p912 p944
private theorem p946 : G l693 l691 8193 := W [3] (by decide +kernel) p945
private theorem p947 : G l721 l718 65537 := L (.W 131073 [3] (.B 150343 .U (.B 160183 .U (.W 262145 [3,11,23] (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,5,13] (.W 2097153 [3,5,7,13,59,71] (.B 2562943 (.B 4194271 (.W 4194305 [3,5,7,13,97,113] (.B 6291437 (.W 8388609 [3,5,7,47] .L) (.W 8388609 [3,5,7,47,71] (.B 15377657 .L (.W 16777217 [3,5,11,31] .L))))) (.W 4194305 [3,5,7,11,13,97,113] (.B 6291437 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,7,47,71,1873] .L)))) (.B 4194271 (.W 4194305 [3,5,7,13,97,113] (.B 6291437 (.W 8388609 [3,7,47] .L) (.W 8388609 [3,5,7,23,47,71] .L))) (.W 4194305 [3,5,7,11,13,97,113] (.B 6291437 (.W 8388609 [3,47] .L) (.W 8388609 [3,5,7,23,47,71,1873] .L))))))) (.W 1048577 [3,5,13] (.W 2097153 [3,7,13,59,71] (.B 2562943 (.B 3145721 (.B 4194271 (.W 4194305 [3,7,97] (.W 8388609 [3,5,7,47] .L)) (.W 4194305 [3,7,97] (.W 8388609 [3,5,47] .L))) (.B 4194271 (.W 4194305 [3,5,7,13,97,113] (.W 8388609 [3,5,7,23,47,71] .L)) (.W 4194305 [3,5,7,11,13,97,113] (.W 8388609 [3,5,23,47,71,1873] .L)))) (.B 3145721 (.B 4194271 (.W 4194305 [3,7,97] (.W 8388609 [3,7,47] .L)) (.W 4194305 [3,7,97] (.W 8388609 [3,47] .L))) (.B 4194271 (.W 4194305 [3,5,7,13,97,113] (.W 8388609 [3,5,7,23,47,71] .L)) (.W 4194305 [3,5,7,11,13,97,113] (.W 8388609 [3,5,23,47,71,1873] .L))))))))) (.W 524289 [3] (.W 1048577 [3,5,13] (.W 2097153 [3,7,13,59,71] (.B 2562943 (.B 4194271 (.W 4194305 [3,5,7,13,97,113] .L) (.W 4194305 [3,5,7,11,13,97,113] .L)) (.B 4194271 (.W 4194305 [3,5,7,13,97,113] .L) (.W 4194305 [3,5,7,11,13,97,113] .L))))))))))) (by decide +kernel)
private theorem p948 : G l723 l722 131073 := L (.B 160183 (.W 262145 [3,23] (.B 524287 .U (.W 524289 [3,5] (.W 1048577 [3,5] (.B 1202743 .U (.B 1281463 .U (.W 2097153 [3,5,7,59,71] (.B 3844391 .U (.W 4194305 [3,7,11,13,113] (.W 8388609 [3,5,47,131,139] (.B 14432927 (.W 16777217 [3,5] (.W 33554433 [3,31,79] (.W 67108865 [3,11,47] (.W 134217729 [3,5,7] (.B 156018241 (.W 268435457 [3,23] .L) (.W 268435457 [3,5,23] (.W 536870913 [3,7,233] .L))))))) (.B 15377567 (.W 16777217 [3,5] (.W 33554433 [3,7,31] (.W 67108865 [3,7,47] (.W 134217729 [3,5,7] (.W 268435457 [3,5,281,5779] .L))))) (.W 16777217 [3,5,11,31] (.W 33554433 [3,5,7,11,19,31,79] (.B 61510271 (.W 67108865 [3,47] (.W 134217729 [3,5,7] .L)) (.W 67108865 [3,13,17,47,7669] (.B 123020543 (.W 134217729 [3,5,7] .L) (.W 134217729 [3,5,7,61] .L)))))))))))))))))) (.W 262145 [3,23] (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,5] (.B 1202743 (.W 2097153 [3,5,7,59,71] (.B 2562943 (.W 4194305 [3,5,7,13,113] (.B 6291437 (.W 8388609 [3,5,47] .L) (.W 8388609 [3,5,7,23,47] .L))) (.W 4194305 [3,5,7,13,113] (.B 6291437 (.W 8388609 [3,47] .L) (.W 8388609 [3,5,7,23,47] .L))))) (.W 2097153 [3,5,7,59,71] (.B 2562943 (.W 4194305 [3,7,11,13,113] (.B 6291437 .L (.W 8388609 [3,5,7,47,139] .L))) (.W 4194305 [3,5,7,11,13,113] .L))))) (.W 1048577 [3,5] (.B 1202743 (.W 2097153 [3,7,59,71] (.B 2562943 (.B 3145721 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7,13,113] (.W 8388609 [3,5,23,47] .L))) (.B 3145721 (.W 4194305 [3,5,7] .L) (.W 4194305 [3,5,7,13,113] .L)))) (.W 2097153 [3,5,7,59,71] (.B 2562943 (.B 3145721 (.W 4194305 [3,7] .L) (.W 4194305 [3,5,7,11,13,113] .L)) (.B 3145721 (.W 4194305 [3,7] .L) (.W 4194305 [3,5,7,11,13,113] .L)))))))) (.W 524289 [3,5] (.W 1048577 [3,5] (.B 1202743 (.W 2097153 [3,7,59,71] (.B 2562943 (.W 4194305 [3,5,7,13,113] .L) (.W 4194305 [3,5,7,13,113] .L))) (.W 2097153 [3,5,7,59,71] .L))))))) (by decide +kernel)
private theorem p949 : G l720 l724 131073 := L (.B 160183 (.W 262145 [3,23] (.B 524287 (.W 524289 [3,5] (.B 1048573 (.W 1048577 [3,5] (.B 1281463 (.W 2097153 [3,5,7,13,59,71] (.W 4194305 [3,5,7,13,97,113] (.B 6291437 .L (.W 8388609 [3,5,7,17,47,71] .L)))) (.W 2097153 [3,5,7,13,59,71] (.B 3844391 (.W 4194305 [3,7,97] .L) (.W 4194305 [3,5,7,13,97,113] .L))))) (.W 1048577 [3,5] (.B 1281463 (.W 2097153 [3,7,13,59,71] (.B 3145721 (.W 4194305 [3,5,7,97] .L) (.W 4194305 [3,5,7,13,97,113] .L))) (.W 2097153 [3,5,7,13,59,71] (.B 3145721 (.W 4194305 [3,7,97] .L) (.B 3844391 (.W 4194305 [3,5,7,97] .L) (.W 4194305 [3,5,7,13,97,113] .L)))))))) (.W 524289 [3,5] (.W 1048577 [3,5] (.B 1281463 (.W 2097153 [3,7,13,59,71] .L) (.W 2097153 [3,5,7,13,59,71] .L)))))) (.W 262145 [3,23] (.B 524287 (.W 524289 [3] (.B 1048573 (.W 1048577 [3,5] (.W 2097153 [3,5,7,13,59,71] .L)) (.W 1048577 [3,5] (.W 2097153 [3,7,13,59,71] .L)))) (.W 524289 [3] (.W 1048577 [3,5] .L))))) (by decide +kernel)
private theorem p950 : G l720 l722 131073 := B 150343 (by decide) p948 p949
private theorem p951 : G l720 l722 65537 := W [3] (by decide +kernel) p950
private theorem p952 : G l720 l718 65537 := B 131071 (by decide) p947 p951
private theorem p953 : G l720 l718 32769 := W [3,5] (by decide +kernel) p952
private theorem p954 : G l720 l718 16385 := W [3,7] (by decide +kernel) p953
private theorem p955 : G l719 l725 16385 := L (.W 32769 [3,7] (.W 65537 [3,5] (.B 131071 (.W 131073 [3,5] (.B 150343 (.W 262145 [3,11,23] (.B 524287 (.W 524289 [3,5,7] .L) (.W 524289 [3,5,7] .L))) (.W 262145 [3,11,23] .L))) (.W 131073 [3,5] (.B 150343 (.W 262145 [3,23] .L) (.W 262145 [3,23] .L)))))) (by decide +kernel)
private theorem p956 : G l719 l718 16385 := B 20023 (by decide) p954 p955
private theorem p957 : G l692 l726 16385 := L (.B 20023 (.W 32769 [3,7] (.W 65537 [3,5] (.B 131071 (.W 131073 [3,5] (.B 160183 (.W 262145 [3,11,23] (.B 524287 (.W 524289 [3,5,13] .L) (.W 524289 [3,5,13] .L))) (.W 262145 [3,11,23] .L))) (.W 131073 [3,5] (.B 160183 (.W 262145 [3,23] .L) (.W 262145 [3,23] .L)))))) (.W 32769 [3,7] (.W 65537 [3,5] (.B 131071 (.W 131073 [3,5] .L) (.W 131073 [3,5] .L))))) (by decide +kernel)
private theorem p958 : G l692 l718 16385 := B 18793 (by decide) p956 p957
private theorem p959 : G l692 l718 8193 := W [3] (by decide +kernel) p958
private theorem p960 : G l692 l691 8193 := B 15583 (by decide) p946 p959
private theorem p961 : G l39 l727 8193 := L (.B 15583 (.W 16385 [3,5] (.B 20023 (.W 32769 [3,5,7,19] (.B 37591 (.W 65537 [3,5] (.B 75181 (.B 131071 (.W 131073 [3,7] (.B 160183 (.W 262145 [3,11,53] .L) (.W 262145 [3,11,53] .L))) (.W 131073 [3,7] (.B 160183 (.W 262145 [3,53] .L) (.W 262145 [3,53] .L)))) (.B 131071 (.W 131073 [3,7] (.B 160183 (.W 262145 [3,11] .L) (.W 262145 [3,11] .L))) (.W 131073 [3,7] (.B 160183 (.W 262145 [3] .L) (.W 262145 [3] .L)))))) (.W 65537 [3,5,7] (.B 131071 (.W 131073 [3,5,7] (.B 160183 (.W 262145 [3,5,7,11] .L) (.W 262145 [3,5,7,11] .L))) (.W 131073 [3,5,7] .L))))) (.W 32769 [3,5,7,19] (.B 37591 (.W 65537 [3] (.B 75181 (.B 131071 (.W 131073 [5,7] .L) (.W 131073 [5,7] .L)) (.B 131071 (.W 131073 [5,7] .L) (.W 131073 [5,7] .L)))) (.W 65537 [3,7] (.B 131071 (.W 131073 [3,5,7] .L) (.W 131073 [3,5,7] .L))))))) (.W 16385 [3,5] (.B 20023 (.W 32769 [3,7,19] (.B 36037 (.W 65537 [3,5,7] (.B 72073 (.B 131071 (.W 131073 [3] .L) (.W 131073 [3] .L)) (.B 131071 (.W 131073 [3] .L) (.W 131073 [3] .L)))) (.B 37591 (.W 65537 [3,5] (.B 75181 (.B 131071 (.W 131073 [3] .L) (.W 131073 [3] .L)) (.B 131071 (.W 131073 [3] .L) (.W 131073 [3] .L)))) (.W 65537 [3,5,7] (.B 131071 (.W 131073 [3,5,7] .L) (.W 131073 [3,5,7] .L)))))) (.W 32769 [3,7,19] (.B 36037 (.W 65537 [3,7] .L) (.B 37591 (.W 65537 [3,5] .L) (.W 65537 [3,5,7] .L))))))) (by decide +kernel)
private theorem p962 : G l39 l691 8193 := B 9397 (by decide) p960 p961
private theorem p963 : G l39 l691 4097 := W [3,5] (by decide +kernel) p962
private theorem p964 : G l39 l34 4097 := B 8191 (by decide) p911 p963
private theorem p965 : G l39 l34 2049 := W [3,5,17] (by decide +kernel) p964
private theorem p966 : G l729 l728 4097 := L (.W 8193 [3,5] (.B 9397 (.B 15583 (.B 16381 (.W 16385 [3,5] (.B 18793 (.W 32769 [3,5,7,181] (.B 40063 (.W 65537 [3,5] (.B 131071 (.W 131073 [3,5,7] .L) (.W 131073 [3,5,7] .L))) (.W 65537 [3,5] .L))) (.W 32769 [3,5,7,181] (.B 40063 (.W 65537 [3] .L) (.W 65537 [3] .L))))) (.W 16385 [3,5] (.B 18793 (.W 32769 [3,5,7] (.B 40063 (.W 65537 [3,5,7] .L) (.W 65537 [3,5,7] .L))) (.W 32769 [3,5,7] (.B 40063 (.W 65537 [3,7] .L) (.W 65537 [3,7] .L)))))) (.B 16381 (.W 16385 [3,5] (.B 18793 (.W 32769 [3,7,181] (.B 40063 (.W 65537 [3,5] .L) (.W 65537 [3,5] .L))) (.W 32769 [3,7,181] (.B 40063 (.W 65537 [3,5] .L) (.W 65537 [3,5] .L))))) (.W 16385 [3,5] (.B 18793 (.W 32769 [3,7] (.B 40063 (.W 65537 [3,5,7] .L) (.W 65537 [3,5,7] .L))) (.W 32769 [3,7] (.B 40063 (.W 65537 [3,5,7] .L) (.W 65537 [3,5,7] .L))))))) (.B 15583 (.B 16381 (.W 16385 [3,5] (.W 32769 [3,5,7,19,181] (.B 37591 (.B 40063 (.W 65537 [3] .L) (.W 65537 [3] .L)) (.B 40063 (.W 65537 [3,7] .L) (.W 65537 [3,7] .L))))) (.W 16385 [3,5] (.W 32769 [3,5,7,19] (.B 37591 (.B 40063 (.W 65537 [3,7] .L) (.W 65537 [3,7] .L)) (.B 40063 (.W 65537 [3,7] .L) (.W 65537 [3,7] .L)))))) (.B 16381 (.W 16385 [3,5] (.W 32769 [3,7,19,181] (.B 36037 (.B 40063 (.W 65537 [3,7] .L) (.W 65537 [3,7] .L)) (.B 37591 (.B 40063 (.W 65537 [3,5] .L) (.W 65537 [3,5] .L)) (.B 40063 (.W 65537 [3,5,7] .L) (.W 65537 [3,5,7] .L)))))) (.W 16385 [3,5] (.W 32769 [3,7,19] .L)))))) (by decide +kernel)
private theorem p967 : G l38 l730 4097 := L (.W 8193 [3,5] (.B 9397 (.B 15583 (.W 16385 [3,5] (.B 18793 (.W 32769 [3,5,7] .L) (.W 32769 [3,5,7] .L))) (.W 16385 [3,5] (.B 18793 (.W 32769 [3,7] .L) (.W 32769 [3,7] .L)))) (.B 15583 (.W 16385 [3,5] (.W 32769 [3,5,7,19] .L)) (.W 16385 [3,5] (.W 32769 [3,7,19] .L))))) (by decide +kernel)
private theorem p968 : G l38 l728 4097 := B 8191 (by decide) p966 p967
private theorem p969 : G l38 l728 2049 := W [3,5,17] (by decide +kernel) p968
private theorem p970 : G l38 l34 2049 := B 2503 (by decide) p965 p969
private theorem p971 : G l38 l34 1025 := W [3,7,23] (by decide +kernel) p970
private theorem p972 : G l38 l34 513 := W [3,5,7] (by decide +kernel) p971
private theorem p973 : G l38 l34 257 := W [3,5,7] (by decide +kernel) p972
private theorem p974 : G l37 l731 257 := L (.W 513 [3,5,7] (.W 1025 [3,5] (.B 1951 (.W 2049 [3,7,23] (.B 2503 (.W 4097 [3,17,47] (.B 8191 (.W 8193 [3,5] (.B 9397 (.B 15607 (.B 16381 (.W 16385 [3] .L) (.W 16385 [3] .L)) (.B 16381 (.W 16385 [3] .L) (.W 16385 [3] .L))) (.B 15607 (.B 16381 (.W 16385 [3,5] .L) (.W 16385 [3,5] .L)) (.B 16381 (.W 16385 [3,5] .L) (.W 16385 [3,5] .L))))) (.W 8193 [3,5] .L))) (.W 4097 [3,17,47] (.B 8191 (.W 8193 [3,5] .L) (.W 8193 [3,5] .L))))) (.W 2049 [3,7,23] (.B 2503 (.W 4097 [3,17] (.B 4513 (.B 8191 (.W 8193 [3,5] .L) (.W 8193 [3,5] .L)) (.B 8191 (.W 8193 [3,5,37] .L) (.W 8193 [3,5,37] .L)))) (.W 4097 [3,17] (.B 4513 (.B 8191 (.W 8193 [3] .L) (.W 8193 [3] .L)) (.B 8191 (.W 8193 [3,5,37] .L) (.W 8193 [3,5,37] .L))))))))) (by decide +kernel)
private theorem p975 : G l37 l34 257 := B 487 (by decide) p973 p974
private theorem p976 : G l36 l732 257 := L (.B 487 (.W 513 [3,5,7] (.W 1025 [3,5,7] (.W 2049 [3,5,7,23] (.W 4097 [3,5,17] .L)))) (.W 513 [3,5,7] (.W 1025 [3,5] (.B 1951 (.W 2049 [3,5,7,23] (.W 4097 [3,17,47] .L)) (.W 2049 [3,5,7,23] (.W 4097 [3,17] .L)))))) (by decide +kernel)
private theorem p977 : G l36 l34 257 := B 313 (by decide) p975 p976
private theorem p978 : G l36 l34 129 := W [3,11] (by decide +kernel) p977
private theorem p979 : G l35 l733 129 := L (.W 257 [3,11] (.B 487 (.W 513 [3,5,7] (.B 631 (.W 1025 [3,5,7] (.W 2049 [3,7,13,23] .L)) (.W 1025 [3,5,7] (.W 2049 [3,7,23] .L)))) (.W 513 [3,5,7] (.B 631 (.W 1025 [3,5] (.B 1951 (.W 2049 [3,7,13,23] .L) (.W 2049 [3,7,13,23] .L))) (.W 1025 [3,5] (.B 1951 (.W 2049 [3,7,23] .L) (.W 2049 [3,7,23] .L))))))) (by decide +kernel)
private theorem p980 : G l35 l34 129 := B 157 (by decide) p978 p979
private theorem p981 : G l35 l34 65 := W [11] (by decide +kernel) p980
private theorem p982 : G l4 l734 65 := L (.W 129 [11] (.B 157 (.W 257 [3] (.B 313 (.B 487 (.W 513 [5,7] (.W 1025 [3,5,7] (.W 2049 [3,7,23] .L))) (.W 513 [5,7] (.W 1025 [3,5] (.B 1951 (.W 2049 [3,7,23] .L) (.W 2049 [3,7,23] .L))))) (.B 487 (.W 513 [5,7] (.W 1025 [3,7] (.W 2049 [3,5,7,23] .L))) (.W 513 [5,7] (.W 1025 [3] .L))))) (.W 257 [3] (.B 487 (.W 513 [3,5,7] (.B 631 (.W 1025 [3,7] .L) (.W 1025 [3,7] .L))) (.W 513 [3,5,7] (.B 631 (.W 1025 [3] .L) (.W 1025 [3] .L))))))) (by decide +kernel)
private theorem p983 : G l4 l34 65 := B 127 (by decide) p981 p982
private theorem p984 : G l4 l1 65 := B 73 (by decide) p40 p983
private theorem p985 : G l4 l1 33 := W [3] (by decide +kernel) p984
private theorem p986 : G l3 l735 33 := L (.W 65 [3] (.B 73 (.B 127 (.W 129 [3] (.B 157 (.W 257 [3,5,11,13] (.B 313 (.W 513 [3,7] (.B 991 (.W 1025 [3,5,11] (.W 2049 [3,7,23] (.B 2503 (.W 4097 [3,5,17] .L) (.W 4097 [3,5,17] .L)))) (.W 1025 [3,5,11] (.W 2049 [3,23] (.B 2503 (.B 3967 (.W 4097 [3,5,17] .L) (.W 4097 [3,5,17] .L)) (.B 3967 (.W 4097 [3,5,17] .L) (.W 4097 [3,5,17] .L))))))) (.W 513 [3,7] (.B 991 (.W 1025 [3,5,11] (.W 2049 [3,5,7,23] .L)) (.W 1025 [3,5,11] (.W 2049 [3,5,23] .L)))))) (.W 257 [3,5,11,13] (.W 513 [3,7] (.B 631 (.B 991 (.W 1025 [3,5,11] (.W 2049 [3,7,13,23] .L)) (.W 1025 [3,5,11] (.W 2049 [3,13,23] .L))) (.B 991 (.W 1025 [3,5,11] .L) (.W 1025 [3,5,11] .L))))))) (.W 129 [3] (.B 157 (.W 257 [3,5,13] (.B 313 (.W 513 [3,7] (.B 991 (.W 1025 [3,5,11] .L) (.W 1025 [3,5,11] .L))) (.W 513 [3,7] (.B 991 (.W 1025 [3,11] .L) (.W 1025 [3,11] .L))))) (.W 257 [3,5,13] (.W 513 [3,7] (.B 631 (.B 991 (.W 1025 [3,11] .L) (.W 1025 [3,11] .L)) (.B 991 (.W 1025 [3,11] .L) (.W 1025 [3,11] .L)))))))) (.B 127 (.W 129 [3] (.B 157 (.W 257 [3,11,13] (.B 313 (.W 513 [3,5,7] (.B 991 (.W 1025 [3,5] .L) (.W 1025 [3,5] .L))) (.W 513 [3,5,7] (.B 991 (.W 1025 [3,5] .L) (.W 1025 [3,5] .L))))) (.W 257 [3,11,13] (.W 513 [3,5,7] .L)))) (.W 129 [3] (.B 157 (.W 257 [3,13] (.B 313 (.W 513 [3,5,7] .L) (.W 513 [3,5,7] .L))) (.W 257 [3,13] (.W 513 [3,5,7] .L))))))) (by decide +kernel)
private theorem p987 : G l3 l1 33 := B 61 (by decide) p985 p986
private theorem p988 : G l737 l736 33 := L (.W 65 [3] (.B 127 (.W 129 [3,11] (.B 151 (.B 157 (.W 257 [3,11] (.B 313 (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5] .L))) (.B 487 (.W 513 [3,7] (.W 1025 [3,5,7] .L)) (.W 513 [3,7] (.W 1025 [3,5] .L))))) (.W 257 [3,11] (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))) (.B 157 (.W 257 [3,11] (.B 313 (.B 487 (.W 513 [3,7] (.B 607 (.W 1025 [3,5,7] .L) (.W 1025 [3,5,7] .L))) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))) (.W 257 [3,11] (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))))) (.W 129 [3,11] (.B 151 (.B 157 (.W 257 [3] (.B 313 (.B 487 (.W 513 [7] .L) (.W 513 [7] .L)) (.B 487 (.W 513 [7] .L) (.W 513 [7] .L)))) (.W 257 [3] (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))) (.B 157 (.W 257 [3] (.B 313 (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))) (.W 257 [3] (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))))))) (by decide +kernel)
private theorem p989 : G l2 l738 33 := L (.W 65 [3] (.B 127 (.W 129 [3] (.B 151 (.B 157 (.W 257 [3,11,13] (.B 313 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.W 257 [3,11,13] (.W 513 [3,7] .L))) (.B 157 (.W 257 [3,11,13] (.B 313 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.W 257 [3,11,13] .L)))) (.W 129 [3] (.B 151 (.B 157 (.W 257 [3,13] .L) (.W 257 [3,13] .L)) (.B 157 (.W 257 [3,13] .L) (.W 257 [3,13] .L)))))) (by decide +kernel)
private theorem p990 : G l2 l736 33 := B 61 (by decide) p988 p989
private theorem p991 : G l2 l1 33 := B 37 (by decide) p987 p990
private theorem p992 : G l2 l1 17 := W [] (by decide +kernel) p991
private theorem p993 : G l0 l739 17 := L (.W 33 [] (.B 37 (.W 65 [3] (.B 73 (.B 127 (.W 129 [] (.B 157 (.W 257 [3,5,11] (.B 313 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.W 257 [3,5,11] (.W 513 [3,7] .L)))) (.W 129 [] (.B 157 (.W 257 [3,5] .L) (.W 257 [3,5] .L)))) (.B 127 (.W 129 [] (.B 157 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.W 129 [] (.B 157 (.W 257 [3] .L) (.W 257 [3] .L)))))) (.W 65 [3] (.B 127 (.W 129 [3] (.B 151 (.B 157 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 157 (.W 257 [3,11] .L) (.W 257 [3,11] .L)))) (.W 129 [3] .L))))) (by decide +kernel)
private theorem p994 : G l0 l1 17 := B 31 (by decide) p992 p993
private theorem p995 : G l0 l1 9 := W [3] (by decide +kernel) p994
private theorem p996 : G l0 l1 5 := W [] (by decide +kernel) p995
private theorem p997 : G l0 l1 3 := W [] (by decide +kernel) p996
theorem impossible {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h5 : 5 ∉ P)
    (h : ∀ p ∈ ([3,7,13,19,79] : List ℕ), p ∈ P) : False := by
  apply p997 C
  refine ⟨h, by decide, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact h5
  · intro p hp hl
    have := (C.hP p hp).1.two_le
    have := (C.hP p hp).2
    omega

end UnitaryJoint.Compact
namespace UnitaryEventResult
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2 (divisibility core25_data force_pair)
/-- Under the excluded-residue hypotheses the exponent is a positive multiple of 2^19.
The joint-case certificate rules out every such unitary perfect number. -/
theorem bounded : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hs he h43 h4 hR _
  obtain ⟨hP, h5, E⟩ := setup hn hs
  rw [he] at E
  have hd := divisibility h4 hR
  obtain ⟨h3, hbig, h13, h7⟩ := core25_data hP E hd (by omega)
  obtain ⟨h19, h79⟩ := force_pair UnitaryFiveLeaf.ledger hP h5 E hd h43
  have hm : 64 ≤ padicValNat 2 n := by
    have : 2^19 ≤ padicValNat 2 n := Nat.le_of_dvd (by omega) hd
    omega
  exfalso
  apply UnitaryJoint.Compact.impossible (UnitaryJoint.context_of_balance hP E h5 hm hbig) h5
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
end UnitaryEventResult

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 :=
  UnitaryEventResult.bounded
