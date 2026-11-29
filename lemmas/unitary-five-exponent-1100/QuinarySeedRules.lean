import UnitaryLowValuation
namespace UnitaryQuinarySieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/- The next two declarations reproduce the merged project lemmas by
@PianothShaveck (core_residue) and @adammcarter (odd_divisor_mod_six). -/
theorem core_residue {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hev : Even e) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + 5 ^ e) : p % 3 = 1 := by
  obtain ⟨j, hj⟩ := hev
  have hmod : 5 ^ e ≡ 1 [MOD 12] := by
    rw [hj, ← two_mul, pow_mul]
    simpa using (show 5 ^ 2 ≡ 1 [MOD 12] by decide).pow j
  change 5 ^ e % 12 = 1 at hmod
  let u := (1 + 5 ^ e) / 2
  have hU : 1 + 5 ^ e = 2 * u := by dsimp [u]; omega
  have hu6 : u % 6 = 1 := by dsimp [u]; omega
  rw [hU] at hd
  have hpu : p ∣ u := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  obtain ⟨v, hv⟩ := hpu
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.dvd_of_mod_eq_zero h0).trans (show p ∣ u from ⟨v, hv⟩)
    omega
  by_contra hne
  have hpmod : p % 3 = 2 := by omega
  have hvmod : v % 3 = 2 := by
    have hrem : (p * v) % 3 = 1 := by rw [← hv]; omega
    rw [Nat.mul_mod, hpmod] at hrem
    omega
  obtain ⟨q, hq, hqv, hqmod⟩ := exists_prime_mod3 v hvmod
  have hqU : q ∣ u := hv ▸ (hqv.mul_left p)
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hn5 : ∀ r : ℕ, r ∣ 1 + 5 ^ e → r ≠ 5 := by
    intro r hr h5
    subst r
    have he0 : e ≠ 0 := by
      rintro rfl
      norm_num at hr
    have := (Nat.dvd_add_left (dvd_pow_self 5 he0)).mp hr
    omega
  have hpD : p ∣ 1 + 5 ^ e := hU ▸ hd
  have hqD : q ∣ 1 + 5 ^ e := hU ▸ hqU.mul_left 2
  have hp5 : p ∉ ({5} : Finset ℕ) := by simpa using hn5 p hpD
  have hq5 : q ∉ ({5} : Finset ℕ) := by simpa using hn5 q hqD
  obtain ⟨_, _, unique, _, _, _, member, _⟩ := facts hP (hK5 e) E
  have heq := unique 3 Nat.prime_three (by decide) (by decide)
    p (member p hp hp2 hp5 hpD) q (member q hq hq2 hq5 hqD) (by omega) (by omega)
  subst q
  have hs : p * p ∣ u := by rw [hv]; exact mul_dvd_mul_left p hqv
  have hsq : p * p ∣ 1 + 5 ^ e := hU ▸ hs.mul_left 2
  exact S_sq hP (hK5 e) E hp hp2 hp5 ((hsq.mul_left _).mul_right _)

theorem odd_divisor_mod_six {m e d : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ho : d % 2 = 1) (hd : 1 + 5 ^ d ∣ 1 + 5 ^ e) : d % 6 = 1 := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 e) E
  obtain ⟨Q, hQ, hQm⟩ := exists_quot_mod (z := 5) (Nat.odd_iff.mpr ho)
  have hQ6 : Q % 6 = d % 6 := hQm
  have h3K : 3 ∣ 1 + 5 ^ e := Dvd.dvd.trans ⟨2 * Q, by rw [hQ]; ring⟩ hd
  by_contra hne
  have hcase : d % 6 = 3 ∨ d % 6 = 5 := by omega
  rcases hcase with h3 | h5
  · obtain ⟨t, ht⟩ : 3 ∣ Q := Nat.dvd_of_mod_eq_zero (by omega)
    have h9 : 3 * 3 ∣ 1 + 5 ^ e := Dvd.dvd.trans ⟨2 * t, by rw [hQ, ht]; ring⟩ hd
    exact S_sq hP (hK5 e) E (c := 3) Nat.prime_three (by norm_num) (hnz (by norm_num))
      ((h9.mul_left _).mul_right _)
  · have hQ3 : Q % 3 = 2 := by omega
    obtain ⟨r, hrp, hrd, hr3⟩ := exists_prime_mod3 Q hQ3
    have hrd' : r ∣ 1 + 5 ^ d := by rw [hQ]; exact hrd.mul_left _
    have hr2 : r ≠ 2 := by
      rintro rfl
      omega
    have hr5 : r ≠ 5 := by
      rintro rfl
      have h1 : 5 ∣ 5 ^ d := dvd_pow_self 5 (by omega)
      have h11 : 5 ∣ 1 := (Nat.dvd_add_left h1).mp hrd'
      omega
    have hrP : r ∈ P := S7 r hrp hr2 (hnz hr5) (hrd'.trans hd)
    exact S8 3 Nat.prime_three (by norm_num) (hnz (by norm_num)) h3K r hrP (by omega)

/-- A divisor certificate may use any odd integer, even an unfactored cofactor. -/
theorem divisor_obstruction {m e d k : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+5^e)*∏ p ∈ P, (p+1) = 2^(m+1)*5^e*∏ p ∈ P, p)
    (odd : k%2=1) (res : k%3=2) (factor : k∣1+5^d) : e%(2*d)≠d := by
  intro hit
  have div := factor.trans (one_add_pow_dvd_of_odd_mul (z:=5) hit)
  obtain ⟨q,qp,qk,qr⟩ := exists_prime_mod3 k res
  have q2 : q≠2 := by rintro rfl;omega
  have qs := qk.trans div
  rcases Nat.even_or_odd e with even|eo
  · have := core_residue hp E even qp q2 qs
    omega
  · have d3 : 3∣1+5^e := (show 3∣5+1 by decide).trans (by
      simpa only [one_pow,Nat.add_comm 1] using eo.nat_add_dvd_pow_add_pow 5 1)
    have q5 : q∉({5}:Finset ℕ) := by
      simp only [Finset.mem_singleton]
      rintro rfl
      have h := (Nat.dvd_add_left (dvd_pow_self 5 (show e≠0 by rintro rfl;simpa using eo))).mp qs
      omega
    obtain ⟨_,_,_,_,_,_,root,forbid⟩ := facts hp (hK5 _) E
    exact forbid 3 Nat.prime_three (by decide) (by decide) d3 q (root q qp q2 q5 qs) (by omega)

structure Rules (d : ℕ) (P : Finset ℕ) : Prop where
  root {p : ℕ} : p.Prime → p≠2 → p≠5 → p∣1+5^d → p∈P
  child {p q : ℕ} : p∈P → q.Prime → q≠2 → q≠5 → q∣p+1 → q∈P
  square {p q : ℕ} : p∈P → q.Prime → q≠2 → q≠5 → ¬q*q∣p+1
  unique {p u q : ℕ} : p∈P → u∈P → q.Prime → q≠2 → q≠5 → q∣p+1 → q∣u+1 → p=u
  separate {p q : ℕ} : p∈P → q.Prime → q≠2 → q≠5 → q∣1+5^d → ¬q∣p+1

theorem rules {m e d : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+5^e)*∏ p ∈ P, (p+1) = 2^(m+1)*5^e*∏ p ∈ P, p)
    (hit : e%(2*d)=d) : Rules d P := by
  obtain ⟨edge,_,uniq,_,_,sq,root,sep⟩ := facts hp (hK5 _) E
  have seed := one_add_pow_dvd_of_odd_mul (z:=5) hit
  exact ⟨fun pp ne nf dv => root _ pp ne (by simpa using nf) (dv.trans seed),
    fun mem pp ne nf dv => edge _ pp ne (by simpa using nf) _ mem dv,
    fun mem pp ne nf => sq _ pp ne (by simpa using nf) _ mem,
    fun mem mem' pp ne nf => uniq _ pp ne (by simpa using nf) _ mem _ mem',
    fun mem pp ne nf dv => sep _ pp ne (by simpa using nf) (dv.trans seed) _ mem⟩
end UnitaryQuinarySieve
