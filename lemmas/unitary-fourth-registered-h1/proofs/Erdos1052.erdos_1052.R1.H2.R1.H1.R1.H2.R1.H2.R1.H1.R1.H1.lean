import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @xlh1551
/-! The 3-divisible case uses a new finite certificate by @xlh1551, adapting @aroth01’s
checker and @adammcarter’s graph bounds. The 5-divisible case is the exclusion theorem by
@AlfredMelson from PR #39927, whose source and divisibility argument are credited below. -/
-- Adapted verbatim in substance from @AlfredMelson, pull request #39927.
namespace UnitaryFourth.Five

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem source_rules {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+5^4)*∏ p ∈ P,(p+1) = 2^(m+1)*5^4*∏ p ∈ P,p)
    (h4 : m%4=2) (h5 : 5 ∣ m) :
    ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1 := by
  have hns : ∀ {q : ℕ}, q ≠ 5 → q ∉ ({5} : Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  obtain ⟨s1,s2,s3,s4,_,s6,s7,s8⟩ := facts hP (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num)) E
  have h20 : m % (2*10) = 10 := by omega
  have hpow := one_add_pow_dvd_of_odd_mul (z:=2) h20
  have h41 : 41 ∣ 2^m+1 :=
    (show 41 ∣ 1+2^10 by decide).trans (by simpa only [add_comm 1] using hpow)
  have a41 := s2 41 (by norm_num) (by decide) (by decide) h41
  have a313 := s7 313 (by norm_num) (by decide) (by decide) (by decide)
  have a157 := s1 157 (by norm_num) (by decide) (by decide) 313 a313 (by decide)
  intro p hp q hq hq2 hq5 hd
  refine ⟨s1 q hq hq2 (hns hq5) p hp hd, ?_, s6 q hq hq2 (hns hq5) p hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 41 a41 hd (by decide)
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 41 a41 hd (by decide)
  · rintro rfl; exact s4 41 hq hq2 (hns hq5) h41 p hp hd
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 157 a157 hd (by decide)
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 313 a313 hd (by decide)
  · rintro rfl; exact s8 313 hq hq2 (hns hq5) (by decide) p hp hd

theorem witnessed_prefix {P : Finset ℕ} (U W : List ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (rules : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1)
    (cert : W.zipIdx.all (fun t : ℕ × ℕ => let q := t.1; let p := t.2; decide ((1 < q ∧ q < p ∧ q ∣ p) ∨ (p ≤ 2 ∨ p = 5 ∨ p ∈ U) ∨
        (q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q < p ∧ q ∣ p+1 ∧ (q ∉ U ∨ ¬ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∨ q*q ∣ p+1)))) = true) :
    ∀ p : ℕ, p ∈ P → p < W.length → p ∈ U := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hlt
    have hlen : p < (W.zipIdx).length := by simpa using hlt
    have row := List.all_eq_true.mp cert _ (List.getElem_mem (l:=W.zipIdx) (n:=p) hlen)
    rw [List.getElem_zipIdx] at row
    simp only [Nat.zero_add, decide_eq_true_eq] at row
    obtain ⟨hpp,hp2⟩ := hP p hp
    rcases row with ⟨hlo,hhi,hd⟩ | (hlow | h5 | hr) | ⟨hq,h2,h5,hltq,hd,fail⟩
    · rcases (Nat.dvd_prime hpp).mp hd with he | he <;> omega
    · have := hpp.two_le; omega
    · exact (no5 (h5 ▸ hp)).elim
    · exact hr
    · obtain ⟨hqP,ho,hsq⟩ := rules p hp _ hq h2 h5 hd
      rcases fail with hu | bad | sq
      · exact (hu (ih _ hltq hqP (by omega))).elim
      · exact (bad ho).elim
      · exact (hsq sq).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem small_candidates {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (rules : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1) :
    ∀ p : ℕ, p ∈ P → p < 1999 → p ∈ ([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ) := by
  let U : List ℕ := [3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993]
  let W : List ℕ := [
  [0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 3, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3],
  [2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 41, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 97, 2, 3, 2, 3, 2, 0],
  [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3],
  [2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 139, 2, 3, 2, 3, 2, 71, 2, 3, 2, 7, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13],
  [2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 83, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 11, 2, 3, 2, 13, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3],
  [2, 3, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 211, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 11, 2, 3, 2, 5, 2, 229, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 17, 2, 3, 2, 7, 2, 0],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 131, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 271, 2, 3, 2, 5, 2, 137, 2, 3],
  [2, 19, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 307, 2, 3, 2, 3, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 79, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 331, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 337, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 173, 2, 3, 2, 5, 2, 17, 2, 3],
  [2, 3, 2, 19, 2, 3, 2, 7, 2, 71, 2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 367, 2, 3, 2, 11, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7],
  [2, 47, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 197, 2, 3, 2, 7, 2, 13, 2, 3, 2, 3, 2, 17],
  [2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 3, 2, 103, 2, 3, 2, 3, 2, 83, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 23, 2, 7, 2, 3, 2, 3, 2, 43, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 439, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29],
  [2, 17, 2, 3, 2, 5, 2, 227, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 13],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3],
  [2, 7, 2, 17, 2, 3, 2, 19, 2, 101, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3],
  [2, 263, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 107, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 547, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 281, 2, 3, 2, 7, 2, 113, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3],
  [2, 3, 2, 577, 2, 3, 2, 13, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 293, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11],
  [2, 601, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 0],
  [2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3],
  [2, 3, 2, 163, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 661, 2, 3, 2, 5, 2, 83, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19],
  [2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 691, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 7],
  [2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 89, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 181, 2, 3],
  [2, 3, 2, 727, 2, 3, 2, 31, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 149, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 383, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 193, 2, 3, 2, 7, 2, 0],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 19, 2, 79, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 17, 2, 3],
  [2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 811, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 23, 2, 3, 2, 3, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17],
  [2, 13, 2, 3, 2, 5, 2, 829, 2, 3, 2, 11, 2, 13, 2, 3, 2, 3, 2, 167, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 7, 2, 3, 2, 3, 2, 17],
  [2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 431, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 37, 2, 13, 2, 3, 2, 5, 2, 23, 2, 3],
  [2, 17, 2, 877, 2, 3, 2, 7, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 223, 2, 3, 2, 3, 2, 179, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7],
  [2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 23, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 31, 2, 229, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 3, 2, 43],
  [2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 467, 2, 3, 2, 3, 2, 937, 2, 3, 2, 3, 2, 47, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 3, 2, 11, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2, 3, 2, 967, 2, 3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 3],
  [2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 0, 2, 3, 2, 3, 2]
].flatten
  have hn : W.length = 1999 := by decide +kernel
  have cert : W.zipIdx.all (fun t : ℕ × ℕ => let q := t.1; let p := t.2; decide ((1 < q ∧ q < p ∧ q ∣ p) ∨ (p ≤ 2 ∨ p = 5 ∨ p ∈ U) ∨
        (q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q < p ∧ q ∣ p+1 ∧ (q ∉ U ∨ ¬ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∨ q*q ∣ p+1)))) = true := by decide +kernel
  simpa only [hn] using witnessed_prefix U W hP no5 rules cert
-- Disjoint-path estimates adapted from aroth01's proof in PR #35099.
theorem balance_q {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*626*∏ p ∈ P,(p+1) = 2^(m+1)*625*∏ p ∈ P,p) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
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


theorem upper_tail {P : Finset ℕ} {X : List ℕ} {N : ℕ} (hN5 : 5 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (led : ¬ 5^5 ∣ ∏ p ∈ P, (p+1))
    (hcl : ∀ p ∈ P, p < N → p ∈ X) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p:ℚ)) ≤
    (((N : ℚ)+1) / ((N:ℚ)-1)) ^ (X.length+4) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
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
      exact ⟨hc, hc2, hnz hcN, s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (hP q (hQP q hq)).1.two_le)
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    exact hcX
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ X.length := by
    refine (Finset.card_le_card_of_injOn g (t := X.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)

  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ 4 := by
    by_contra h
    apply led
    let T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q+1)
    have hT : T ⊆ P := fun q hq => hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have h1 : 5^T.card ∣ ∏ q ∈ T,(q+1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact (pow_dvd_pow 5 (show 5 ≤ T.card by change ¬ T.card ≤ 4 at h; omega)).trans (h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT))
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (X.length + 4) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (X.length + 4) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  exact hpath.trans hRbound

theorem five_ledger {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (E : (2^m+1)*626*∏ p ∈ P,(p+1) = 2^(m+1)*625*∏ p ∈ P,p) :
    ¬5^5 ∣ ∏ p ∈ P,(p+1) := by
  intro hd
  have h1 := hd.trans (dvd_mul_left (∏ p ∈ P,(p+1)) ((2^m+1)*626))
  rw [E] at h1
  have h2 : 625 * 5 ∣ 625 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    simpa only [mul_left_comm, mul_assoc] using (show 625*5 ∣ 2^(m+1)*625*∏ p ∈ P,p from h1)
  have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
  · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
    omega
  · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
    have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
    exact no5 (h5 ▸ hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem numeric :
    (1+1/(2:ℚ)^64)*(626/625) * (∏ p ∈ ([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ).toFinset, (1+1/(p:ℚ))) *
      ((2000:ℚ)/1998)^(([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ).length+4) * (2000/1996) < 2 := by
  decide +kernel

theorem exclusion {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (h4 : padicValNat 2 n % 4=2) (hm : 64 ≤ padicValNat 2 n) : ¬5 ∣ padicValNat 2 n := by
  classical
  intro h5
  let possible : List ℕ := [3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993]
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ))
  have hzn : 5 ∣ n := (dvd_pow_self 5 two_ne_zero).trans ((hS 5).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
    exact hr5 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  change (2^m+1)*(1+5^4)*∏ p ∈ P,(p+1) = 2^(m+1)*5^4*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have no5 : 5 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self _)
  have hcl := small_candidates hP no5 (source_rules hP E h4 h5)
  obtain ⟨s1,_,s3,_⟩ := facts hP (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num)) E
  have hns : ∀ {q : ℕ}, q ≠ 5 → q ∉ ({5} : Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  have htail := upper_tail (X:=possible) (N:=1999) (by decide) hP
    (fun c hc hc2 hc5 => s1 c hc hc2 (hns hc5))
    (fun c hc hc2 hc5 => s3 c hc hc2 (hns hc5)) (five_ledger hP no5 E) hcl
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have hsmall : ∏ p ∈ P.filter (fun p => p ∈ possible), W p ≤ ∏ p ∈ possible.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have hbal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(626/625)*(∏ p ∈ P, W p)=2 at hbal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ possible) W] at hbal
  have hm64 : (1:ℚ)/2^m ≤ 1/2^64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have ht : ∏ p ∈ P.filter (fun p => p ∉ possible), W p ≤
      ((2000:ℚ)/1998)^(possible.length+4) * (2000/1996) := by
    convert htail using 1 <;> norm_num
  have hlow : (1+1/(2:ℚ)^m)*(626/625) ≤ (1+1/(2:ℚ)^64)*(626/625) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hnonneg : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have hle := mul_le_mul hlow (mul_le_mul hsmall ht (Finset.prod_nonneg fun p _ => hnonneg p)
      (Finset.prod_nonneg fun p _ => hnonneg p))
      (mul_nonneg (Finset.prod_nonneg fun p _ => hnonneg p) (Finset.prod_nonneg fun p _ => hnonneg p))
      (by norm_num)
  rw [hbal] at hle
  exact (not_lt_of_ge hle) (by simpa only [W,possible,mul_assoc] using numeric)


end UnitaryFourth.Five
namespace UnitaryFourth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound tail_bound exists_child two_mul_le B_anti B_nonneg B_step one_add_le_B two_pow_of_no_odd_prime)
-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => (c != 13 && c != 313) && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 4).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 4 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 625 * X.prod ≤ 626 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 4 == 0 then 0 else if (5 ^ 2 * succProd X) % 5 ^ 4 == 0 then 1 else if (5 ^ 3 * succProd X) % 5 ^ 4 == 0 then 2 else 3

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 626 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h13 : c ≠ 13 ∧ c ≠ 313)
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) : 5 ^ 4 ∣ 5 ^ b * s :=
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
    refine mem_opens hcX ⟨fun e => C.hc13 p hp (e ▸ hcp), fun e => C.hc313 p hp (e ▸ hcp)⟩ fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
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
  · have h2 : 5 ^ 4 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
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
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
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
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 128 + 1) * 626 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 626 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
    refine mem_opens hcX ⟨fun e => C.hc13 q hqP (e ▸ (hg q).1), fun e => C.hc313 q hqP (e ▸ (hg q).1)⟩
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
  have hledB : ¬ 5 ^ 4 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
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
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

end UnitaryFourth
namespace UnitaryFourth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem root_power {m d q : ℕ} (h : m%(2*d)=d) (hq : q ∣ 1+2^d) : q ∣ 2^m+1 := by
  simpa only [Nat.add_comm 1] using hq.trans (one_add_pow_dvd_of_odd_mul (z:=2) h)

set_option maxRecDepth 100000 in
theorem context {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h5 : 5 ∉ P)
    (E : (2^m+1)*626*(∏ p ∈ P,(p+1)) = 2^(m+1)*625*(∏ p ∈ P,p))
    (hm : 128≤ m) (mod4 : m%4=2) (hthree : 3∣m) : Ctx P m := by
  have hn {c : ℕ} (hc : c≠5) : c ∉ ({5}:Finset ℕ) := by simpa using hc
  have h13 := root_power (d:=6) (q:=13) (m:=m) (by omega) (by decide)
  obtain ⟨s1,_,s3,s4,_,s6,_,s8⟩ := facts hP (hK5 4) E
  refine ⟨hP,E,fun c hc h2 h5 => s1 c hc h2 (hn h5),
    fun c hc h2 h5 => s3 c hc h2 (hn h5),fun c hc h2 h5 => s6 c hc h2 (hn h5),
    s4 13 (by decide) (by decide) (by decide) h13,s8 313 (by decide) (by decide) (by decide) (by decide),?_,hm⟩
  intro hd
  have hD : 625*5 ∣ ((2^m+1)*(∏ p ∈ P,(p+1)))*626 :=
    ((Nat.mul_dvd_mul (five_dvd_two_pow_add_one mod4) hd).mul_right 626)
  have hD' : 625*5 ∣ (2^m+1)*626*(∏ p ∈ P,(p+1)) := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hD
  rw [E] at hD'
  have h125 : 625*5 ∣ 625*(2^(m+1)*(∏ p ∈ P,p)) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hD'
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 625) h125
  rcases Nat.prime_five.dvd_mul.mp h with h|h
  · exact (by decide : ¬5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
  · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    exact h5 (((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp hd) ▸ hp)

set_option maxRecDepth 100000 in
theorem initial {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h4 : m%4=2) (h3 : 3 ∣ m) :
    7 ∈ P ∧ 13 ∈ P ∧ 79 ∈ P ∧ 157 ∈ P ∧ 313 ∈ P := by
  obtain ⟨_,s2,_,_,_,_,s7,_⟩ := facts C.hP (hK5 4) C.E
  have a := s2 13 (by decide) (by decide) (by decide) (root_power (d:=6) (by omega) (by decide))
  have b := C.s1 7 (by decide) (by decide) (by decide) 13 a (by decide)
  have c := s7 313 (by decide) (by decide) (by decide) (by decide)
  have d := C.s1 157 (by decide) (by decide) (by decide) 313 c (by decide)
  have e := C.s1 79 (by decide) (by decide) (by decide) 157 d (by decide)
  exact ⟨b,a,e,d,c⟩

end UnitaryFourth
namespace UnitaryFourth.Quick
open UnitaryFourth
/-- Read a fixed-width field of a nonnegative integer. -/
def field (bits width i : ℕ) : ℕ := (bits >>> (width * i)) % 2 ^ width
def displacement (i : ℕ) : ℕ := field 0x14686803630368009850711a91d51a7813715d00020008448179d0a21ab40601c54002003802206a0006003c9970000d0635dc9080008c710f0443b0000fec1058a20017c00b11bc04500480031d341664f5400d4740002058407e2a48a36009053818295c70008d49001403200653b60f8c0df006842e2414000008c6b8109c0051680cbf30c000603741a106e09ab00a021b26108430ad400005684233c0433b00011b9065003d021c0052bb800862b433801480f5161522301c43540074006006c0a40f7400601e903f0bf80020af03ad0d04001009400f063800208e4a66000005d219c0100e542d649403aa17e500f00140000020005095c099285486a018016007b48be19110d3003000a0cc037f3568a610e2482a1124002000026d0c340101f0c1de2874cf778340ec02580001eec018311c0002fcc27f3d90bf935ec0d90014000010c65f05e04cc15d48e71e8007f00002b20005201102c00000102c500109d81a8001522e40e752a012200148bb281802e1ba408f06d004d3f5814e05800f044913eb014c0ef2d2470c418c08700192c2002802100000000000622000009a000008a0198005332417d1b647820d9403505205ba1f8c1791ac4c4b336402714f4000000c83b20a46f7004c0ba04892c9542d5070d2c184068512d0000ca536c02fb45cc000001c4e313a8780358c7f5004c003000975100601e4204c2310014172000039521d494c29b10c90f697f70d880030024012003400a11400c51584000433959b12f42ba6e0000802b8055000887a00440180010005000031d15a0fc424e85240014050008091010041cc10289c5141cc3919a002f0000003055942e0f143750bc400324d4207156caa1000c6ed090c854002499f124166d31980610a1400d0004001010414a001000005981480018bd424d000100002e9031c3df000007b0d780000bc491321280053ef400c00240030de40010260557099809a004013803280930024019028450e26712ae0b70005644c6d8001811c082c25d00044532184c8800302a800083220bd80000aa879665b82fe00588590fe0006031801e00144d023b101425e45940004039007c00d324c2b6072c854004049a003457d24b0001000116e1c60c0f0c8818514c000b15c80020c982183994008002c00000240013eec0001660082082428c011400a33188b72d6001503540120fb0026009447b03100f60f4c0b2441c004024400f00042d607751052ec528200208c53a2c00530450800bf8a740b9c9550b409db042861a5bd480d118400500301df0e2c3581afc9073d705bf00009e226ac64a20c0821685401c069862d000c000002c55c5e9cd5504906b9002c0210bd00002f8530406c8002000008d043c5b70014df807f0018000001803a001f0e4c00f001116909448e11b0822c1a6047100180e50bdca3708d86fa085800006a49292cc44c5001023f000018306d13080b0c31709047cc001950800a030f000c64332b402b008c00d000014938a00d000083ff1ae400203580000008d1d162861c352425f000c0b54574c111b9800b5cb80090514016150000f06d0af60b484e1001401b0024d600d140093368001002450000309780ad52eb116416611601880080007000c20b000000e001052e0078126214000405241220474a070a982051cd05f5000088300b0007002c00001743cb15ac15207698e80ac8006001833f01b42d00038001042431005cc001002c1882528a5c000c01700346bc000468300003ae03c00490e24003001c0121d95b4314b496b2ba800208e447f294513b003c003073800400640060d6003d265c098061c0000cd03351f7414e23080080184be1137486e01a0001000800001fc1415910005060121d5c340080c7c07c1b644f504d4001005c0071978c124c2c000039400021ec764205c006002400336f800576a811c05a400111f800600000073cc42863cac01e288c0163fe00e903480f600580f8085c00608b80001c8c09612ac7530df81ca1a75a21002c305501812810b00cd04b06c114ec00700000260c441fd19e84e101f4ce4093514e0014e5009ccdfc80b4e8d1c8c0030b28866377c2c563d400d5a20fab00143241e9488e3a4884b000404f00391aa150493c146c57a1c800285878f8620681d909b03120000873002008e3cbc7e522d000111907de455c10200000042ec435736080880d60a46112410e1c040000020501007c0000cc49d70004014001036a0018007004400258d80000005e5b0b20576272826e00047a443f41882dc05773f1d58000249344e8c00005156d200145f7002cb8f00080182f1401507845de00043d10ff800c1d08e4c00000000011036002413d000008d00482b73a601ec02580683a241b802c800b000473d0a1c00702e412f17481d74df823f24a001a3858622061420e14d85333cf00f2000473d29e400169c8f6704380371738409008005106ac001000c5310078229054c91c14d4da10068da400009fa32305080018bb300002b2062caec001c90500152a415f801c123c2d018d0a5e3bc0a841df4f86006c082267ca27028c62808b409205184ce01e415c014017600c0038045020d2bf83802234556000c5f404489f9039ca2339580250610e130355654000400d504010226dc07842dc25b21e805735e800508a4328175878f0f2001c000000100384de1298cb2094800017d418c22ac23a092800900040240004af3003c000004c00000500000b30c2a1a68b110eb8b060b1408e00600ad0b540021268003000000a0008c6309e4004014c021000c05b1748046122c00b0338464517002610b47a800011f3503c142006401c133800d20ac02200504de4c6400a000801f000005129f05750044f5c003c20d008c80e00380b9027808d05581cd0034534000802d0018433000ca7d18c419c18580781a101910fb40e9025400405c86030fc00cc1c4cea4373c695064c48f05b06770d2840e001c6d200193ed003000200707e00170002000095f1c0cb3c0e6c00040102514984d74125421a068000e720c00200ac52905fc36924600d6022000032900093fc8ca70bf490b54a482e04d84820de4423119c002069c69c106c004036d04300181b909cc00721900002074000001c0100bb94740750c0a0000089064c4090018156091804706cc56a0008007002800305c460714889a93ce80e50000957000c00307a4001525800002f571b1c8c01201e454601308ed00041040ce4d26002435204c879322a006800a0006001c07d464004b12e42a539640000074caf00180280fac9db00003a6000428300083d900c003626f006d01b0293081c2af0958df01b200f327100000710004113c5e3124c4e4606c97a23dc5b50d100031cf00b402250de0cd43a6000000202409ea004012a21e41d037050db07d42a2000000033a0cda0004083000c13608682cb38cd23500000be000c47704a0579000001d201c002002831a44d400b1c544994028cf100000e4001c1fe000c01d153c017118896823f002921e001914ac03b1ca901d0000016168ca5d0010b100008000001000800140f9003d08230fc2e64b300065a4cb2e336001907fc5965c3c0050f5ca9e035d349002401d000400100180aa0e3cbd506ac5da0e9c0000b4c5a6150400f09dc5e7028813b1b2828e4160d5c5d4d56d06880b83c1801658e02ce00180042ec401300050db0b5041e0bac3ce1459cd933e00002a4000b0df00251444133028c0175ce480e00280081504003000400500d86c632456e4130c02a07d83c9075c00000bc31f036044209089f200000ca1d0924902d0c610ac413801ec00d135c00b00000000b048910000000130c0c946e444043a50510004d5f0ee800c000801000140020018001000d0b1032813d0484005030400912a437818186803be80a35814c8521106850078e0b0010aa7001816d258cb6d23fcf132a1d3360ca8000002806707b8248064c8c63368303250c32f0064ef902a80ea0b4000502184af0eb002025c02ff294465609c847706c40001d6842d1404d8405900011e9498e0728b88004828a000040b00340341a2002a001836f00009c6001c0081010000073000017c86ab06c04060858a3c42105750938043000070d00f817c012c006378000d02b8843441c21c00008d8000800503488341ed404e038c000055001b36a03fc13ec9a6007004a164c64b00d464b1794462000092c00f8000059c0d302f42e04b7c001412d0a53ca477009ec0010018235295c9bf02ac15a0c0c2c1004c73600e83a106a07b747f004a1694019019484c3e6466f46cc39d009c3e70008005156800100000011c480170488054016823e029800002c432400948a9010051000004f40330d31000cecf000c0080a7400a08d80072574014002086d00dcd16027c05912cc05401a4a2f0f7c00604c423b294c0260480043171000e11c0026000407f00f0b3d0dc42e51cada0f088400100a84ca0c0801300085db04e829a0ed801563e02af00200000000e08001c00000010be034c351017000200002cb00ac951000402701e829c1cc80922a38c8f29943aa00004cc0b945050cec000029c1b90af40bf138925f01f42eb1350000353002c03b84a502fc0010000000040809f00185e1038c6b804d802300007d004c80020304617096c00302c82ed00ed8f3100c0020000396001c0750000000000000306b800004dc00400001c5001c00b1770ab4001401706a803d00bc82e1088113050da330b301b9003477601180110bb806507383d4083c0ba07b8f80024800a17c108c0004438143c002240801421b0006005043e0320043010c9cd08b024f0f846891dbc00204f4d830e7400340a40c408941e50f5026b009423508f44dc1574062139826b 14 i
def divisorIndex (i : ℕ) : ℕ := field 0x10081800010301402010200c00066880002000000000000000400000480800010000c00010080400000000802040080000010d8000000030040000000040000000000000040040201010000000008040000000000001000000201000040001008000a00038f40401020000200000040201010040005000040f290000000000000400000003000000080006014080402000000408000000800000101c00000080002020080004010081402010680402000000004030080686000080c0601010080207018040002000000373008000007000000200008000201008bc0202008040408010089400008280407008040003008040e020080400002980800010000802010000000000080000000080000000100000000000400070000802001181000080000402010080802000000402000480c000600004000100d54020000000000601004020200800020f000740201030043b89000040005020040400008040200000000001048000200008000200000080201010180401028000200000048c01000043e020000402000080000000000000010000004010000002000080806020000002ef0800002010080800000000c02010100402020180400000080404010080402000201004030080402000880406010080800170081000060180402030080824000100008040000000000080a40010e8040e00000080000000000000068000204000040001000040000000340000000040c000000096010000000010081c0401008040400000040601008040000000181201000000162078000001000063400000280800000056603010002c0101804000100004000200800000300000000003800020100804024201028880200008000100004000300008000500801c4040000406150080000010080000000000028010000400000080802000101c0400050040201008000401018040201008140201b904c0202000080047008040600008000a000000800000055c00000100002010080402030000400010380802010000402011d80002010e81402030b57402040080405169e8100201008000201010000c01008040200008095802008000200000040201008040400000040201b78041801008041c0103804040501800060200000b8000000000000204800010080c0406008300400008000400008000202008040602008080000010042a030400032000100006010080000000280000270000404010000404000054400010094002030080406010081000000080014100100400000180802000000002010000400100000574055300416010085c0001000080405008100021008000203000c80c0203004000001004020000800040100000020100008020100808000100808160301008100000804020101804000301004000203000020100dd800020000002010082802000000002000006c007c01804060000824020000004007207004020000000100100008000108804000100004000e0180c4200000040001a8008000100a400001468007e000600004000080402010080002010005c00040005c0201008000a01000080202008001200008080c0700960020100004020104800000000800000000804000000110000101008020000000023200004000001010b6005b8040001000040000000080200010032200000080002011440000020000003008040201008140200000080200010040c010081802000000000000980800000000400030000800000080804010100402000500400000080c02000e004000000004020401804000214010020400814020100802380000800000000800020000804000000004020200044017e0080c000101804020101244ee440180400000501800010700000000700000000000002000100002010380000000080408000003c0a000180002010080002000002c040000808020200024e4000080002030000406000100416030000c06010000002000081c020100008000132004000001018000000004002400910061501000020000004000601000020000800020e0080404010101400010000406000000400000002c00000880002010000002010080402020080430030000000010600404000080c020007004040001004020200834001501004140300804c007000040259010180611020040013200040201048000601000040001008000008008000200000040e053e00000030402802000000404060000402020000408010000400043280004010080800000000c000000818020000804000122004020400004000001002b2010000022bd0080802010380402010180402010081c100001804000100800360600cdc0000010000201010144c010080402020080220020100400000080000010080c02110880402020080092000084004070090c640102804060a020080803008000200008001600000000200008040201008380203050080007018040c0100834020101d1c042301820020200d1002010000802010080404011e00406010000c0203000040400008080200008280001010040001008040203008000200010040203000300205028040c0000df40201008070a010200800030081402090080c0213010040201a30040211008040202000000200008040200bb8000200008044c010200000010101532005f0000001008040801008040201008040c01008180001018040e02030000201000000005010642a010080404000081c0001008040005020040203008040605000040401010042601013d002010081046010580404010080404030300402019381b1c0b008080e41008080201008080202010040200038040202008040201008081a080181002010080802010180000040b00400010288408020080416350016402010000800020080402080080002022a8080001058000a00120083e000000c06070080c020100804061b008000402008040602008100e0100804020100004041c0089c00010100402017a80002024280002000080442000100404000180802040080404050080e84010080400010080402010300c02030100402250600000110080404010180c020000804ce080080c18010080402010980402010100402010000402000080000010003c0201000082001010080200000040200008040001c301002000081802030100400000100802010380402030180c020100804020100806f00402808020101000000000004020001858020000000080100009be011200402010080074010100402000500400000080402010200c000200000000100000000200d4c00010080800020000800000100004010080404010100c0e0209c6400010100414050000c0202030000601010100000008002a04008040601010908934030000000000040201020005e000100400000200402010080000010081208010001002010100a260101004020100048020100800000100000040100004023d0100402050001000010001002030000402020000800000000002002580c000100004000400818020000010020001008020100004060100000060100805ec06000040c04018000802018000003c780006000080000018300c0601000000601008180002000040005000000201010200000000000a0000800000f00800020100804000000000040100000000100000400a00800000006004000000800000900808980200804ac000000002016480800010080802000080000006c80004000100004000081400010080802027e004080100808040100804000200800000200804100001000020200800020000804000100008000000000102400004000100800260100000000000804000400c8c02010100416000080002010000000030094402000180402030300400000080036010001002010233802010101800110004c020100004020500004020600804020426808360100800040201000040100014020001800020200808020e00000000007800001004000080001004020600a1004411545400017c818041b000040201008000202000080a030092002000083000010000456000080000010082400020000006010000c060200004000101000040000800000101124020101008040100804020b0080412010100800050080402012e00406010000b1090008000601000040002010000201000040200078040202008000a0000800020700028a0010000406000100802040080404010080802020080000010180800002c00006000080c0a2e00000020100804f00100804020f00005bc010100006010000000990083002016980402016c0040400018000402010000202000040a01008000407000040a002c00400070080436000100402000100424010080802010080402020000c052700348380100808040401804ab28018065a01000040a010080402050123c0617000000001000080003000000000010180000008040000008000200000040001000000401c18040200008180600010004c0001000020000000080100800043f4000004050000c0400020000601008040201000040001008000205008000200000002e0000004000101806e80200808020200818001c00804020200800100101804024801828000100804022b0280404290080404010080dd6040080a96013f011a201080040201008053c0000800e200020200001010040201008500800000040400000000c01070040200000040a01010040001008000201000a8a0020049802030000002001781406108680402020080c020101804020400808e2020080c00010082c020100804020300818020100004020401818020100804020100808020209004020101004140c01090000100004000200804000100004060c008040c1e008080e03008080c010a004025104004020c008040202610042e03008000216008340001635040a020100002010080708030100c040212004001a668080001008040201028040200010080c150100402000020802010005c02020000c00020080004010400002010080800010180c040000808020100004018201000020101808060100805d00106804024f00008020200004020001004080100028000d0600402000080402050080002000000004010000802000000402008c01404016a80c0001008066400008040200000004402008000200008001400000000005010040ced0000568080100000044e808020100004000000804000100004020100804060201800040100800020300800020001004ec01020082409008046401048043600008000001008040c010000400010042c0201008040a030002c0400000000201008040201010000200008080204000040a01000080201000040200000040201000080200008140e010183c9c01010080c00000040202008040602008040211008080a01038014603010040006000040a01000040803000040202008100602009404602000080200000080002018040001000280c12018000402008042401008040201000027c0000800020000d2006020100400010156c02010303c08c10080436030b0000413020140201008040402018040401020082e01200000601040001400040040001030000000008000403000380200008000001018100401000040401000000001038010200000040002009840402ab07c000100004060502804080100dd40203008040202010100200008200211008040200010700204008040013010040400008040001008003600188000201008040601440023e050100418480000c02030081002030081402010100802016d00402045a80402070080c0200004246e0000884057f0000404000081000010080c08d5000000801010040000018040001000000201000000333018040200000000200008000200008781a02008080201008f4080a0081008020487c02010000402010a800020100004020100006ce020080402020120c020200808029c0101c000100848000200004020000804000100004060c0100006000d0080a010000402010080802010100002030080000010082c04070100804010080802032588c0001008040401008040002008080601040040201008040201000080a01a48080601008040e01008080804009d0000000800220c00804040300ba804010101c0202030040201008043001010580001c680402020080d3a03010180400008200e0102808020100e4c020200810025301060020174da802020100402000d004040100804000d77dec0215008004a0201804060000cbc0b81020040200040041401008042e010103002000080802030082c020004804020103000020200d7806020000402020080602010080804020080400032400400010080402040084c020107814026b008000201008040200008040c010102802018b804020143800040400800020118004020c01015660200824040100004000100810020200004060100804020101004622a00804520101008060200800000a000040200038040a011380402017d80404010000402000083800010000802190180dd00000008185e01004120100d380403010080201000080201008040200010040e010181806010080002010200c0213008042e010000000010000000050080002010000002020303c02010080402000000404020300414010080402018e80002050600002070000000020080000000000002010080c020000004020187058020000b08000000000001901000000802000000401004060300018014d00824000000000000101004000100800000000d800c0000838000b008041a0000008041300800020a0180406010000400000780810010000004150081c48076e00c0a0105014060a040040207010040203008080201009541601008041a020180402020a80402010092c0446008040401008080401070040201008040e060180402010080c02031d00402120100c020101004020200864ba0100804020100804220100848a0010080406010082c080200805c203b18143a0200804020106004022300aa0040200810049d00804080100804020101130040100804020102808020201004020100804020101aa8660101004020100804060100808020202818da010101806010103002020100404010080402010100402010082802030080802010f0080a01050040803008043403008040a0500cacae01008040201008043a0300804060100804080100b9006020d8080401008041a010a5140201008040c01008041a012200c1603008040202040140401208040801010040203008040209008101a010180402010080c0203010040601150081801008040202008300201008486e1d0080402010200402030180c0203008040e02008400203010080202009840c020080894010080c02010080402030100408020080407000080804030200406013d806193f00d3008200080534010080802979e10c02070881018010080c0208020040a14008040204008080a010080c1c51010040201039a4086800804060100804020102804020201006f40900838020200805b6170080402010100402060301802010180c1802008040e02008040223010400201008040210ae0380601010040e0600804020300808020100804026e0a80404050100408090604804010083c040100804960100c211e01088200c17012500201008140201045c002020080c02010301c4a03020040601008040402028040401028041401208040201b680406020080806010080402010080c02031b004020100ae004027c0040201038080c010080402210300402770480c020300804060100804020400808020100824020201cda5801700040401230040801010041206008040201010043202010140201558080401590a402010080c0202028040212150053001010080201008040379008051c0109004020100804080102004460c0101810035c0041d0700808500101804a602008040801008045c0101008020501c041001008040202078cc060a01004020100804060101014060701004040100804040e02004060101004020102004020600e0004010280413400580c02010080402010080402015c8d8020700804020101004020201004020801008020301008020101025d001008040201080040c0200900020600808020100818082603804040100804020101804020100804020b028040416090080602008041009038081e0501004041e010480c0101004056c0d8040403009140205008055e0200808020101804060500814057c0080644010100402390080810f10080c16010200404020080402010101802020080c0202190102a02008040201008040c01010040201010040401009d40c020081806050400c06f00080402010080802010800802010080c16010180404020080444010100c020204dc4160102c4408010081402030080406090385c40047e804040100804020200c48021308804c40101804020101004020367808020100805ac029080402010080402010080808010080408010081002030080c0201c900ad2010100402042400402030080410010080715520100402ff008080206008040a0200804020201808040300abaa80209024040c01044020202018020100804020500804040101810020100804020102004020202808020101804021c01004020100824020300804020101808280100804020300804020301804020e0480c0401008740202008080206008080205018240e0100808020101024020c221000403030040209008400802070040a011581804090080c04010080c28011b8040c010080802010080420030c8041212008f4027a00808020100b9b180200804020187804020100804020100820de010080802010080402010180402fe0c8980c012ead802040282402026581c08021600802040085806590180406011283058020280c02250a80406090080402030080402010283404040080c02050080c0401008fc02020380404010080408bf020ec020101018d6015200422028d80802010081c02d0008080401088040801008040201040080201008040a01008083e01058d01c052a004021203884f201390040203008040201b5808040e01810020700c08020101040025a008040203008081e070080402010131402039c00406010082c021401008020b028040202008041c010800404010080402014580402070180802010080804c30080402060080d52020080ecc010081804010081c020103840040200804022b048040e03010100201010040201008040202008140201040082c030080c26010281166010080802010080402010483c0201008040a990082408020080802010080406110083c02010080c0212024a802040080806020080402020080406c70080402010201002020299802010100402010180402080080802060082c0401008040201008080201178080201038043c010080c02020080404070080402010080404010080598030080c043400858041c010046c020100406090081c060200808020106034040200805182b010040c0100804020108011dc01010080a030080402010080402030111804010085c04070104402f3010100201008042a050300c020102004020101068280100840020201804020100c794a040088c020201009e408008040201060040e010080806010081c600101084020100804020306008060100804040e00810020e00804060401010020101004060200804020100808036101080020100804061103004040200804700a00804040c01010020200804120600808200201804020e0097402061c8087c010480404017d00402010080c2c0100a546e01008040a0200a48042900804040103807160b01004022c0200402020380406010140c0c0100804200201804440103004020100808085446004040100804020100804020a0200c027f018380205008040c010080544020100c02060100402010080c02070080802010084402010100c02040080404010080402010100402020080402013700404020200402020280404010101c020200804020301a2c02010100804640380404021a0a002010a8040c010257c02010200c060b01300760101818020103004100100804020100804020102804100201004020200804020100cec0201008080202008080202010045a010082c02010580804011100432020081c040206806480101804036e00804020700804060c0100406010301004030080406060080c02c80080464010081c020100804020800c28260253804022b008040401008040a630121802010080c024f010080e02040040601008040401018100201008040202008900202010040339010042a07008086e010080410010080802010080402010100802010100466010100402030100402010100402010100402090081c02010080c0206008201601008f00401008044e020082c06010080c0201b280896020080402010283c12010080802020081802010080402010080402020189002010080402130080404030080404010080402040080c02190100c02020080c0201008040401928280202020040206068040c020103002010080c02020200418020180408fd018180404008080629008080402050040401008040602190040601390b00e020181408110380c300100810020100804020200804060500804060200804020100810020700b8c100200a28020500808060a008040202028b80c0100804040100804024000a80020100a840222008040202008080201008045e020081c0a01010240401410040401010c0020b1700802090100c029f1381802010482c02020082002010080402010180802010082002010280c0601010080202760043a01008041a0357004060500878022e0408c020600804020100808020201808020c008040801988040208018200401008140c010080802d4009ac06010280402010080544030080802010080406020080406020481c020100806b401020040e0104004020f0380c0602010080201008040201010040e010094c040101840200101004020a00804041c008065cdd008d006010100804060080402010080802010102818090083c021300a6c1803008041e010101c02010282002070300404030100c020b0100c029c00808040200808040200804040b0e9140a04008080206008040201008040202010040243008300201010040401008300e010200804600080402030080432020101c0202ac0040a020080460030080402010084802010c88802010081002010090c0201008062802008100201008080201008040c010080c0201c80040204028040201008080604008140201008080201010180243008040202008440c0a030240201008100601008100401008040202008040201008080208008040a0100804040100844020104814021900810020702cc0020401004020100804040200810040103010b601010040c02028040201010040601008080202018380401b400802030080418019a8ac040101820020600804020e0080402c400804020501005ae010080402020080402020080422060081002020100402010082002010080402030800c0a030080c801a0180478010200404010080c0601008180401008140401080140201008040403021042ab00080802010100c0201008040602010180218018040401008080203020082601009d4020150804fa010080402180080402050100404014900402030080404010280404010787c0201008040201008600201018040a05009b016030681002030f00404020080512010100804040b004040101808021d0080402010104c0201078040207008040215008040201030941a0109004020201008e00300850020100804ea01008180e020080440030080404010081dee01008040408008040201008040202030041e0c0500802010700c02011a80402720580404010100c0203010043a010100402010080802020080402020100404010100804080080402010100c0e01010080203048080c01050040201010080201060040625008042c0a00806740100808024400804060100808040101810021d008247e0300804040104804020100804020101804ca010280402061980c820100804020101064020100a5802100081c02010780412010180402bb0300402010600404020180c020100808060106b9404010080802020400802010100c040100849360102014020101804046a2f104048c0080c0201008040601010040201008045a010203002010100406010080408060080404010080802010083002011180802010480404010080406010080402010080c02010780402010480402010180402010080c040a01804088b0080818010302004010080c08010180496010089c2c0119004140a04004020100804083a018b8ba01010040403008080401008040401008040c0400804020100804020a008286c020080402010780dca01009cc04054700404010080c0203008b008010081006010180402030b004e20101004060101004020100804020149804c802008040208010080201018040201010080e5f008040201008780201008040201008180401010080201038080b87a500c020200804020e048044001008046803008d806010080402010080412010083c020305804020382810140301804120f0d008050300828020d008080a02018040401008040e040080402020080402010180406010286c0201008100201008040241008040201018080202020041801008340401010200e010080802010080402010080424020080402010400c02010080c02010080c02010080402010180c04010104c02010200c022a01804520200804020101004240a0092802015e00416010180414011f804020200808021001004020b010bc02010700408050080c020101808040102008081500804020100804080d0080402030280402020100c020100804020107804040300804020c0181404010180404019a004020102808020102004040100804f001019200a3a0880402020080808010083c0601010100804588080e0101008020100804440100804040100804b8040180422090906c020101808020101008020100814020265008080101804100100804847600804021700820e603008140205010080205008040201010080201008040401008040c010300414020182004060100402e70080ec801038040201008040a0300804020d0480c04020081802010e00402010182c04010100404110080c04020180402010380416010080408010082802030200406020103806020180404040083016050080402010080402021a00402020100404010c8040205010043c93010a406120080406010080402010081402290080402012101c04010080402610080c020100804020100808040100810060200804020301804042e188340801028040201008088a0103804020401004020501004020503004180100804020102804021d00804040301004020100804020100814080401008020201004040c0f8040c0400804040100808020300810040107014020200808040800804080108804060200804020101004060101004043c008040201008680201040040208008040201008140c1b008040c0103818020100804020700804040c010080801008040801008b8020400804020103804020100808060100804020c1080406120080426020304404010380c4801018040e01008040202008041401010041201010380201008040201008040a0100804020500814020700948020100d3c04031e8840201008080202008080202010140221008044c010080c24010080402010080802160400402010180402010a00402010080402010080802040081406010180416010180c02010100402010080402010080402010081c080104804100401814040100804120101008020800804100100804020101004021401098040100808160100818021f098280c020380402021080c02010100802010080402030680406310081002020080402010080c0202008055a020080c0c02008040404008080201018080204010040205010040601010040201008040216008040a010980c04010080404010080c020d0103002010100c0201010041601 9 i
def divisor (i : ℕ) : ℕ := field 0xd605cc9dd714462bca221b83d07c87e82e4d6413c5a6099a6703ebac81e90a40f38ce046d5d01c02e80d75fc05f92602d9fd016c3280a768c0505660253f30100b6807c0e4035fce018ead00c543805a78402bb5e01412b009e06804921c021e0e010229007aca803afb401c87600e1ad006d05803615401ad8600c9cb0063fe8030dfc01734200b8c10055ad80293bc0149aa0097b10044338020fb40106820079250037e9801b23c00cfca0063770031b68017c4400b36200539f0029c18014684009eda004ed70026eb80134a4009616004a4100245c8011df4008c8a0045490021b48010c9c00843e003f0d001e78800e4a40071fe0038cf001c37800e12c0068c60034370018bf800bb04005d6e002e33001703800ae64005516002a25001491800a04c004cf60025d900128c80091ac00483200233500117680088c4003f5e001f0d000f478007a24003b32001d35000e7c80072d400389e001c45000e1e8006fbc0035e6001ad7000cf6800646c00310a001855000c2480060dc002f7e0016f7000b5e80059d4002bee0015bb000a6580052f400291a00144d000a0d8004f0c00272200137b0009a78004b7c0023360011830008a280044e40022160010f1000857800427400207e00100f0007fe8003ed4001eb6000f4f0007a18003adc001d2a000e5900071a80037fc001bb6000dd50006c6800362c001b0a000ceb00066380032ec001966000c890006398003094001822000c070005fd8002dbc0016ca000b110005818002bc4001556000aa900054f8002a040014fe000a7b000531800295c001462000a130004e380026a400131e00094300049280024740011b60008bf00044f800226c0010e200086900042980020a400101e0008050003fb8001f84000f3e0007570003a88001bf4000dee0006bb0003518001a14000d0600066500031e80018bc000c3e00061100030680017ec000bce0005d10002e580016fc000b660005ad0002d5800169c000b3200058f0002b28001574000a5e000529000293800146c000a2e00051500028580014240009d60004e100026080012f40009520004a3000249800122c0008d200045d00022a800113c00087e00042500020d800103c0008120004070001fe8000fd40007e20003e50001ef8000f1c0007720003ad0001c58000ddc0006e600036d0001ad8000d6400068e00033b00019b8000cd400065600032900018e8000c4c00060a00030100017c8000bd40005ce0002e300015e8000aac00054a0002930001468000a1c00050600028100013580009a40004ca00025f00012c800095c0004a200024b00012080008ec00047200023300011180008740004160001f30000f5800079c0003be0001d30000e680007240003820001bb0000db80006c400035e0001a50000d1800064400031a0001850000bf80005ec0002ea00016f0000b380005840002ba00015b0000a8800052c00027a00013900009b80004cc00024a00011b00008c800045400021e00010d00008380004040001f60000f100007780003a40001ca0000e300006f800034c00018e0000c500006080002fc00016a0000b3000056800029c00014600009d00004b800025400011600008900004180001fc0000e200006d000035800019c0000ca00006100002c800014c00009e000049000023800010c00007a00003b00001a80000bc000056000029000012800007c00003a000017000009800004400001a00000b0000038000014000006000000 25 i
def branchPrime (i : ℕ) : ℕ := field 0x1bb0000004d7f7000591ff4db00000dd0a4900001bd8fdf00000001bd90016d140e13000016474db000586d82790002c36c13d000121b3ffd03741ccc1bd01ba0e660df00123f24f6d02dfdc101133dffef7ffff02da3e92df7000034777ff005b47f496f9fff6ffff7f0d0368787ff0002089671d0001044b38f013fffeffdf016cffeb77f00b67fdd9110005a897f6d00f6001eff701ec003dfff7bf414a09ff3d7e163baf50004d7afd2f000b67fabfd0005b3fd5ff00072ffffdf0013ff5fff7000135eb5eb005867dddbf00046b34b7f000b512ffff0009ebae24f041129a7cc300016a24bff0001044a69f0001cbfe8ff000000059170000000164500000000b2300000001cb7000193e6b1700233ec75ff002dce8d347d3e1d583c1f00000580b7f0000000b8f9000000125ad0000007e07f0000000d9ff03dfd17bfdf0002bffffff00000036fd90000035328100001b7bfdf00000009ab7000000013570000001267f00006dbfc910036dffe7ff004bdffffff0000000b7550000000000b00000000003000000002f9000000422770000001089d0000000844f000010898bf000004225ff0000000001d000267187ff000099c61ff00006e8666f000065a5b6f00000099c61000016cefdf000b66f725f0000b66f725000591fe8ff000196a1db700072143b9f0004ce126c7003f7d05fff00340f0ed9f009ff7b001f03ffce0013d01ffe70009f0161b6a1ddb001646847f701a06d16bfd00d0368b5ff027fffdffbd005b3feec8972fff7fffff1efdfc0141f0000e42cde5000e5f8cfa300b67faeffd005b3fd77ff000b22eee5b00f5ffa0ff7016fff47a3f00340eebb910015ebcf7b300037b067ff0397fffffff02c8d1ffe8f000b5125ff7000235891b70002ba3c9050000000260b0000001a85700000000017000010ab9ff0003cf6090100000001ad700000024b4700000000cb500000000829007bfa2f7ff0000005537b0000001b7ed000000026ad000000006d9000000093010000000007100000000757000000021130000000b0cb00000118a11000247ddc0700000002d9d000008c5507000dec4bc7f07bffdef7ff01efff7bdff0f7ffbdffff00000001ec100007f0a641000dd041b4f00016cf405f0002436dfff0003cffff790001e7fffbd00005c5f9ff00079ffffff0000005c5f9000127ffc8700069f0dfff00000008cc50000000637f00000010ab9000000009a900001a14fff00000004d6b000092bd17f000000dbdff00003f061b70004bdda07f00000000db700000005e9f00000000013000000000e3000000001df0000000017f00000844c5d002c36df07f000b68a1ddb0002087464f0d0395a3fff000090d9fff001a078407f000e5f47ffd001a3ac52ff0005bfbafff001a3b47ff7000f5ffa001009fff6ffdf0247fed1b9f000832bf6df006e820630703dfa0a505f00247ecc00702da3e01fff005b3fffd5f0000e5ffe31000046b1267000000016cf0001e7ffa470000f3fffdf00000b8bf1f00008cfb1d700013fbf601000015d51b700000004c150000000727f000000018df00000042ae70001e7bfffd000a292c9a7000055fd3a7000000013d50000000065b0000001b79f00000d07bff0000064fc0f00000553fff00003deffdf0000000dbf700025e7ffff000001b7bfd00000009319000000208b70006a51fd170000000036d00000b67aff0000fe148970001647fdff0001064abd70007b07c17d00591fe8423005b47d25bf013ffedffff00e5ffbfff7003f7dfe09f0016468f30f0001cbffffd001a3bf47f70004ffd7ffd00027febfff000e433fe8f000106578730005b3d0f2f0091fb66dff0f7effff7ff0004ffd7aff0000659ea3b00027afffff00079ffefdf00000011a1f00127ffc87f0000000855d00000a3da7f000000092d7000024b8bf700000193f03000000553ff0000004971700001a947ff0012f7f63810000000002b0000000003b0000000002f000000135fd00068ecd70100002d9df9f00072fa3fff0000000e4310000e5f873f00037b063df002d9febbfd013fffedfff03ffde800410002d9fffeb00001bd831f004ffffffff0026bd7ffeb000f5f8201f004feffdef70fff7d0010100069f0fdff0000005754700000000727000000051f70000c4ef07f00001554fdf00000013fbd0000024b8b700009ac8c7f0000006853f00000004d5900000006db70001eff0517000000004bd0000000006d000000844e700f7ffbdef700b23fd08ff0007b07df410000001c86105bffd17fff00010657d5f0002c3405bf00e5fff30ff07ffbdfffff048ffffff6d00681dc3fff000e5f8c19f0000832bf7f000f5f82fdf00003cfff7f09fdffbdfff0009fdffbdf000013fb60100000079fff0000000319f0000000018d00000001b7f00000000dbd000000004d5000b0c05fff000d0395e8f000b7f75ffd03dffef7fff00123f6c49f001ebff41ff00068efffff000d1df6dff000072fff1900027ffeb4b000079ffefd000d3e1ffff000000011a100000003c85000064fc0ff0000553ffff0000049717f000000006df00097bfb41f000000000250000042262f000001cffff00005a8587f00003d83c0700024367e7f00000118aa10000008c551016ff3f57ff0007219fd2f0003dfbe1010005b47c07f001c866c13f00121b6fff700000002e3f00000000d0f0000009301f000000002f5000000002ef00000000b6500000591f7f000000b0c05000002c356f0004ffbd801007bf7bff7f000026bc3ff00000007219000049fdab5000002baa370000005c6d7000000001b70000000001f000000001cf0000004ffc3000b68f80fd001ec003dff03ffde7ffff00004195f9f00003477db70000000035b000000049690000000026b0000000f7e700000025ef70004bdfffff00000009aff00000037b1f000821d193f000b0db525b00048fc93f700000b67a9f0001cbfebff00000000397001e7b7bf7f00069f0f7ff00000005c7d000000001c900000189e5f000079efdff0000353504b00000009fc70000000017b0000b23ffff0048fc93f7f000340f0ed90000e433faf0007bf7bf7f00007afc17f00002358937000000005b30fff7effff70000f3dffff000000024b50000000025f00001fc291300001bd897900016cfffff000020cafdf00016e7ffff000001602df0000000016f0000001b77b0007bffdedf0005b39ffff000000586db00123ff68dd0016cff5dff00001554ffd000000000c7000000027af000000009eb000000002e3001efe8bdff00000001777000000dec7f00034768fff0000000157f00000000049000000036f700003dfe0c1002d9cffff7001cbff7fff000026bd6bf0001fbeff05000000b0cb901ffefdffff0007ffbc00100000aaa7ff00000009ebf000000000ef000000000bf0000000f6070000681b45b0004fffb7ff0009ebffedf00000dec19f0000f5f82010000011ac49000000005bf000000002dd000001b76330000000003d0000135f07f0002c8d08ff00000b67f6d00009fff7ff000008d624d0027f7fef7f00000034f8700000002ddf0000078fc1f0000016cefd0000005b3d5000247ff92700000832beb000010ab69f0000097bb41003dffef7bd000b7ffa0c3000000013ff0016cedb6df000065a1f0f000000000e500000079edf000001ef7ff000f7ef7fff00048fff6df00001cbff1900000009fdf00001647fdf00001ec1fff003dfa0a5050001a07876d00091fb4b7f00009ffafff00009fffe1d0000397fd1d000000068ef000000121b700004fe3ff70000127f675000000aff7b001a3b477ff000000dec1900000027feb000fff38005001fbfef9110000046b12700ffff7ffff000000013f90000002d9eb0013ffeffdf00001cbfe8f00000f3fffd00000001efd00000001ef700000000097000002d9ebf0003477e8ff0000e5fffff0000079ffff0000013388b000b7ffa3ff0007efbd85f0000099c013000000b512f000000f7e7f00001efffc100000586dbf000000b23ff000020c95c300002da3e0100001e7ffff000000079ff0016d1ff7ff000013ff5af0000000486d000000b677f000004f5c07000016cff5700000003cf70000000079f00009fffebf0000003cf7f000000009fd000036dffe7000009fff6d000090dbc07000027febff000000397ff000009af5fd00000f607ff000005c6d7f000123f7fff0000027febf00000b67faf000002d9feb000004195f9001fbff01ff00000068eff00000013fff000006dbffd00000000f7f0000000b23f000046260910000020cafd0009ffff7ff000000004ff0000000247f000009fc7ff000000003df00001c867ff0000001efdf00000004bdf00000072fa3000016d1f0100000004fff00005b39fff00123ffdb7f000000d3e1f000091f927f0000010657f0000016a25d000000aaa7f0000036dfff01fffef7fff00000f7f45f000fdf8001f0000f7ffbdf000f6001e7f000002d44b9000013fbffd00000f7ff81000069f0fdf00004feffdf000003cf7ff0000f7fffff000004fffb70000f7ef7ff000000e5fff0000009fff70000397ffff00004ffff0f00002c3405b000121b7fff00000003cdf000007bf3f7000046b36fd0000069f0f70000000007f000009fdfff00004f5fff70000007bffd0000000f7ff001efff7bdf000000001e70000034f87f0000034768f00002359b7f000004d7aff00000e5f47d0000027f7ff001ffefdfff000007bffc1000009ebfff0007fffe7ff0000003dfff00003cf6f7f000000247ff0000024367f000003477f700000016fff0003fffdedf00001efff7f00003dffef7000f7effff70000090d9ff0001efdffff00001ec003d0000072fa3f00000f7ef7f00002dfe7eb00003f7d05f000009ffff70000013ffff00000486cfd0000027fdff0001fffeff700000f6001f00000f7ffbd0000007ffbd00000b7ffa300001ffe7ff000016d1ff7000007bffdf00000001fff00000003ffd00001fbff010000003ffdf000001efdff000000fff7f00000f7eff7000fdffffff000002da3ff000001ffefd0000001ffff0000247ffff0007fffffff000000ffffd00003fffdff0000007ffff00001fffef700000ffffdf000003fffdf 44 i
def hint (v : ℕ) : ℕ := divisor (divisorIndex ((v / 2003 + displacement (v % 2003)) % 9001))
def candidate (N d j : ℕ) : ℕ := 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1

def fastWin (X Y : List ℕ) (N : ℕ) : Bool :=
  decide (2*N-1 < 2*N) && (subProds (opens X)).all (fun d => (List.range 4).all (fun j =>
    (5 ^ j * succProd X) % 5 ^ 4 == 0 || decide (N < 5 ^ j * d) ||
      (let v := candidate N d j; candOk X Y [hint v] (2*N-1) v)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem step {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : fastWin X Y N = true) : St P X Y (2*N-1) := by
  let F := (subProds (opens X)).flatMap fun d => (List.range 4).map fun j => hint (candidate N d j)
  apply extend (F := F) C h
  simp only [winOk, fastWin, Bool.and_eq_true, List.all_eq_true] at hc ⊢
  refine ⟨hc.1, fun d hd j hj => ?_⟩
  have hh := hc.2 d hd j hj
  rw [Bool.or_eq_true] at hh ⊢
  rcases hh with hh | hh
  · exact Or.inl hh
  · right
    change candOk X Y F _ (candidate N d j) = true
    simp only [candOk, Bool.or_eq_true, List.any_eq_true] at hh ⊢
    rcases hh with h | ⟨f,hf,hok⟩
    · exact Or.inl h
    · obtain rfl := List.mem_singleton.mp hf
      exact Or.inr ⟨_, List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨j,hj,rfl⟩⟩, hok⟩

/-- Products of subsets up to the given cap, discarding larger partial products early. -/
def capped (n : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: t => let a := capped n t; a ++ ((a.filter fun d => p*d ≤ n).map (p * ·))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem capped_mem {t : List ℕ} (h : ∀ p ∈ t, 0 < p) {n d : ℕ} (hd : d ∈ subProds t)
    (hle : d ≤ n) : d ∈ capped n t := by
  induction t generalizing d with
  | nil => exact hd
  | cons p t ih =>
    rw [subProds, List.mem_append] at hd
    rw [capped, List.mem_append]
    have ht : ∀ q ∈ t, 0 < q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rcases hd with a | a
    · exact Or.inl (ih ht a hle)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp a
      have hp := h p List.mem_cons_self
      exact Or.inr (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨ih ht he ((Nat.le_mul_of_pos_left e hp).trans hle),by simpa using hle⟩, rfl⟩)

def quickWin (X Y : List ℕ) (N : ℕ) : Bool :=
  decide (2*N-1 < 2*N) && (List.range 4).all (fun j =>
    let w := 5^j
    (w * succProd X) % 625 == 0 || (capped (N/w) (opens X)).all (fun d =>
      let v := 2 ^ (Nat.log2 (N / (w*d)) + 1) * (w*d) - 1
      candOk X Y [hint v] (2*N-1) v))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem quick_step {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : quickWin X Y N = true) : St P X Y (2*N-1) := by
  apply step C h
  simp only [fastWin,quickWin,Bool.and_eq_true,List.all_eq_true] at hc ⊢
  refine ⟨hc.1, fun d hd j hj => ?_⟩
  have hh := hc.2 j hj
  rw [Bool.or_eq_true] at hh
  rw [Bool.or_eq_true,Bool.or_eq_true]
  rcases hh with hh | hh
  · exact Or.inl (Or.inl hh)
  · by_cases hd' : N < 5^j*d
    · exact Or.inl (Or.inr (decide_eq_true hd'))
    · right
      apply List.all_eq_true.mp hh d (capped_mem _ hd _)
      · intro p hp
        exact (C.hP p (h.1 p (List.mem_filter.mp hp).1)).1.pos
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa only [Nat.mul_comm d] using Nat.le_of_not_gt hd')

inductive Shape where
  | upper | lower | advance (t : Shape) | branch (p : ℕ) (yes no : Shape)

def valid : Shape → List ℕ → List ℕ → ℕ → Bool
  | .upper, X, _, _ => upOk X
  | .lower, X, _, N => lowOk X N
  | .advance t, X, Y, N => quickWin X Y N && valid t X Y (2*N-1)
  | .branch p t u, X, Y, N => decide (p ∉ X) && valid t (p::X) Y N && valid u X (p::Y) N

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem valid_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ t X Y N, valid t X Y N = true → St P X Y N → False
  | .upper, _, _, _, h, hs => up_kill C hs h
  | .lower, _, _, _, h, hs => low_kill C hs h
  | .advance t, X, Y, N, h, hs => by
    rw [valid, Bool.and_eq_true] at h
    exact valid_sound C t X Y _ h.2 (quick_step C hs h.1)
  | .branch p t u, X, Y, N, h, hs => by
    rw [valid, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hp : p ∈ P
    · exact valid_sound C t _ Y N h.1.2 (incl hs hp h.1.1)
    · exact valid_sound C u X _ N h.2 (excl hs hp)

/-- Decode postorder tree instructions. The validity check applies to every decoded tree. -/
def decode : ℕ → ℕ → List Shape → Shape
  | 0, _, stack => stack.headD .upper
  | k+1, bits, stack => match bits % 4 with
    | 0 => decode k (bits >>> 2) (.upper :: stack)
    | 1 => decode k (bits >>> 2) (.lower :: stack)
    | 2 => decode k (bits >>> 2) (.advance (stack.headD .upper) :: stack.tail)
    | _ => decode k (bits >>> 12) (.branch (branchPrime ((bits >>> 2) % 1024))
              (stack.tail.headD .upper) (stack.headD .upper) :: stack.tail.tail)

def K (X Y : List ℕ) (N : ℕ) := ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m → St P X Y N → False

theorem page {X Y N size bits} (h : valid (decode size bits []) X Y N = true) : K X Y N :=
  fun C => valid_sound C _ _ _ _ h

theorem B {X Y N p} (h : p ∉ X) (a : K (p::X) Y N) (b : K X (p::Y) N) : K X Y N := by
  intro m P C hs
  by_cases hp : p ∈ P
  · exact a C (incl hs hp h)
  · exact b C (excl hs hp)

theorem W {X Y N} (h : quickWin X Y N = true) (a : K X Y (2*N-1)) : K X Y N := fun C hs => a C (quick_step C hs h)
end UnitaryFourth.Quick
namespace UnitaryFourth.Quick
def l0 : List ℕ := [7,13,79,157,313]
def l1 : List ℕ := [5]
def l2 : List ℕ := 3::l0
def l3 : List ℕ := 11::l2
def l4 : List ℕ := 19::l3
def l5 : List ℕ := 31::l4
def l6 : List ℕ := 37::l5
def l7 : List ℕ := 37::l1
def l8 : List ℕ := 43::l5
def l9 : List ℕ := 43::l7
def l10 : List ℕ := 61::l5
def l11 : List ℕ := 61::l9
def l12 : List ℕ := 109::l5
def l13 : List ℕ := 109::l11
def l14 : List ℕ := 127::l5
def l15 : List ℕ := 127::l13
def l16 : List ℕ := 151::l5
def l17 : List ℕ := 151::l15
def l18 : List ℕ := 379::l5
def l19 : List ℕ := 379::l17
def l20 : List ℕ := 439::l5
def l21 : List ℕ := 607::l20
def l22 : List ℕ := 877::l21
def l23 : List ℕ := 877::l19
def l24 : List ℕ := 991::l21
def l25 : List ℕ := 991::l23
def l26 : List ℕ := 1213::l21
def l27 : List ℕ := 1213::l25
def l28 : List ℕ := 3511::l21
def l29 : List ℕ := 3511::l27
def l30 : List ℕ := 3967::l21
def l31 : List ℕ := 3967::l29
def l32 : List ℕ := 8191::l21
def l33 : List ℕ := 16381::l32
def l34 : List ℕ := 16381::l31
def l35 : List ℕ := 19423::l32
def l36 : List ℕ := 19423::l34
def l37 : List ℕ := 37633::l32
def l38 : List ℕ := 37633::l36
def l39 : List ℕ := 63487::l32
def l40 : List ℕ := 63487::l38
def l41 : List ℕ := 131071::l32
def l42 : List ℕ := 253951::l41
def l43 : List ℕ := 262111::l42
def l44 : List ℕ := 262111::l40
def l45 : List ℕ := 507901::l42
def l46 : List ℕ := 507901::l44
def l47 : List ℕ := 524287::l42
def l48 : List ℕ := 524287::l46
def l49 : List ℕ := 1048447::l42
def l50 : List ℕ := 1048447::l48
def l51 : List ℕ := 3596287::l42
def l52 : List ℕ := 4194271::l51
def l53 : List ℕ := 4194271::l50
def l54 : List ℕ := 3596287::l50
def l55 : List ℕ := 253951::l40
def l56 : List ℕ := 262111::l41
def l57 : List ℕ := 262111::l55
def l58 : List ℕ := 524287::l41
def l59 : List ℕ := 602143::l58
def l60 : List ℕ := 602143::l57
def l61 : List ℕ := 1048447::l58
def l62 : List ℕ := 1048573::l61
def l63 : List ℕ := 2096893::l62
def l64 : List ℕ := 2096893::l60
def l65 : List ℕ := 1048573::l60
def l66 : List ℕ := 1048447::l60
def l67 : List ℕ := 524287::l57
def l68 : List ℕ := 131071::l40
def l69 : List ℕ := 253951::l32
def l70 : List ℕ := 262111::l69
def l71 : List ℕ := 262111::l68
def l72 : List ℕ := 253951::l68
def l73 : List ℕ := 8191::l31
def l74 : List ℕ := 607::l19
def l75 : List ℕ := 439::l19
def l76 : List ℕ := 607::l5
def l77 : List ℕ := 619::l76
def l78 : List ℕ := 619::l75
def l79 : List ℕ := 991::l76
def l80 : List ℕ := 1213::l79
def l81 : List ℕ := 1213::l78
def l82 : List ℕ := 1279::l79
def l83 : List ℕ := 2557::l82
def l84 : List ℕ := 5113::l83
def l85 : List ℕ := 5113::l81
def l86 : List ℕ := 2557::l81
def l87 : List ℕ := 1279::l81
def l88 : List ℕ := 991::l78
def l89 : List ℕ := 1213::l76
def l90 : List ℕ := 1279::l89
def l91 : List ℕ := 2557::l90
def l92 : List ℕ := 3967::l91
def l93 : List ℕ := 5113::l92
def l94 : List ℕ := 5113::l88
def l95 : List ℕ := 7933::l92
def l96 : List ℕ := 7933::l94
def l97 : List ℕ := 3967::l88
def l98 : List ℕ := 5113::l91
def l99 : List ℕ := 8191::l98
def l100 : List ℕ := 16381::l99
def l101 : List ℕ := 40903::l100
def l102 : List ℕ := 63487::l101
def l103 : List ℕ := 63487::l97
def l104 : List ℕ := 131071::l101
def l105 : List ℕ := 253951::l104
def l106 : List ℕ := 253951::l103
def l107 : List ℕ := 300823::l104
def l108 : List ℕ := 300823::l106
def l109 : List ℕ := 349183::l104
def l110 : List ℕ := 349183::l108
def l111 : List ℕ := 524287::l104
def l112 : List ℕ := 720763::l111
def l113 : List ℕ := 720763::l110
def l114 : List ℕ := 1048573::l111
def l115 : List ℕ := 1048573::l113
def l116 : List ℕ := 1654531::l111
def l117 : List ℕ := 1654531::l115
def l118 : List ℕ := 1799731::l111
def l119 : List ℕ := 1799731::l117
def l120 : List ℕ := 4194271::l111
def l121 : List ℕ := 4194271::l119
def l122 : List ℕ := 524287::l110
def l123 : List ℕ := 131071::l103
def l124 : List ℕ := 40903::l97
def l125 : List ℕ := 16381::l97
def l126 : List ℕ := 8191::l97
def l127 : List ℕ := 5113::l97
def l128 : List ℕ := 2557::l88
def l129 : List ℕ := 1279::l88
def l130 : List ℕ := 1213::l88
def l131 : List ℕ := 607::l75
def l132 : List ℕ := 31::l1
def l133 : List ℕ := 37::l4
def l134 : List ℕ := 43::l133
def l135 : List ℕ := 43::l132
def l136 : List ℕ := 73::l133
def l137 : List ℕ := 73::l135
def l138 : List ℕ := 109::l133
def l139 : List ℕ := 109::l137
def l140 : List ℕ := 127::l133
def l141 : List ℕ := 439::l140
def l142 : List ℕ := 439::l139
def l143 : List ℕ := 739::l140
def l144 : List ℕ := 739::l142
def l145 : List ℕ := 1279::l140
def l146 : List ℕ := 1279::l144
def l147 : List ℕ := 127::l139
def l148 : List ℕ := 37::l132
def l149 : List ℕ := 19::l1
def l150 : List ℕ := 31::l3
def l151 : List ℕ := 43::l150
def l152 : List ℕ := 61::l151
def l153 : List ℕ := 127::l152
def l154 : List ℕ := 199::l153
def l155 : List ℕ := 397::l154
def l156 : List ℕ := 487::l155
def l157 : List ℕ := 487::l149
def l158 : List ℕ := 1951::l155
def l159 : List ℕ := 5503::l158
def l160 : List ℕ := 5503::l157
def l161 : List ℕ := 8191::l158
def l162 : List ℕ := 12703::l161
def l163 : List ℕ := 15607::l162
def l164 : List ℕ := 15607::l160
def l165 : List ℕ := 16381::l162
def l166 : List ℕ := 16381::l164
def l167 : List ℕ := 131071::l162
def l168 : List ℕ := 249727::l167
def l169 : List ℕ := 249727::l166
def l170 : List ℕ := 262111::l167
def l171 : List ℕ := 524221::l170
def l172 : List ℕ := 524221::l169
def l173 : List ℕ := 524287::l170
def l174 : List ℕ := 699007::l173
def l175 : List ℕ := 699007::l172
def l176 : List ℕ := 1048573::l173
def l177 : List ℕ := 1048573::l175
def l178 : List ℕ := 524287::l172
def l179 : List ℕ := 262111::l169
def l180 : List ℕ := 131071::l166
def l181 : List ℕ := 12703::l160
def l182 : List ℕ := 15607::l161
def l183 : List ℕ := 15607::l181
def l184 : List ℕ := 8191::l160
def l185 : List ℕ := 1951::l157
def l186 : List ℕ := 397::l149
def l187 : List ℕ := 199::l149
def l188 : List ℕ := 127::l149
def l189 : List ℕ := 61::l149
def l190 : List ℕ := 43::l149
def l191 : List ℕ := 31::l149
def l192 : List ℕ := 11::l1
def l193 : List ℕ := 19::l2
def l194 : List ℕ := 23::l193
def l195 : List ℕ := 31::l194
def l196 : List ℕ := 37::l195
def l197 : List ℕ := 61::l196
def l198 : List ℕ := 73::l197
def l199 : List ℕ := 73::l192
def l200 : List ℕ := 127::l197
def l201 : List ℕ := 127::l199
def l202 : List ℕ := 229::l197
def l203 : List ℕ := 229::l201
def l204 : List ℕ := 367::l197
def l205 : List ℕ := 487::l204
def l206 : List ℕ := 487::l203
def l207 : List ℕ := 733::l204
def l208 : List ℕ := 739::l207
def l209 : List ℕ := 1951::l208
def l210 : List ℕ := 1951::l206
def l211 : List ℕ := 8191::l208
def l212 : List ℕ := 16381::l211
def l213 : List ℕ := 16381::l210
def l214 : List ℕ := 31231::l211
def l215 : List ℕ := 31231::l213
def l216 : List ℕ := 131071::l211
def l217 : List ℕ := 131071::l215
def l218 : List ℕ := 8191::l210
def l219 : List ℕ := 739::l206
def l220 : List ℕ := 1279::l207
def l221 : List ℕ := 1951::l220
def l222 : List ℕ := 2557::l221
def l223 : List ℕ := 2557::l219
def l224 : List ℕ := 8191::l221
def l225 : List ℕ := 15607::l224
def l226 : List ℕ := 16381::l225
def l227 : List ℕ := 16381::l223
def l228 : List ℕ := 40927::l225
def l229 : List ℕ := 40927::l227
def l230 : List ℕ := 131071::l225
def l231 : List ℕ := 216967::l230
def l232 : List ℕ := 216967::l229
def l233 : List ℕ := 262111::l230
def l234 : List ℕ := 378583::l233
def l235 : List ℕ := 378583::l232
def l236 : List ℕ := 499423::l233
def l237 : List ℕ := 499423::l235
def l238 : List ℕ := 524221::l233
def l239 : List ℕ := 524221::l237
def l240 : List ℕ := 524287::l233
def l241 : List ℕ := 524287::l239
def l242 : List ℕ := 262111::l232
def l243 : List ℕ := 378583::l230
def l244 : List ℕ := 378583::l242
def l245 : List ℕ := 499423::l230
def l246 : List ℕ := 524287::l245
def l247 : List ℕ := 867871::l246
def l248 : List ℕ := 1048447::l247
def l249 : List ℕ := 1048573::l248
def l250 : List ℕ := 1048573::l244
def l251 : List ℕ := 2096893::l248
def l252 : List ℕ := 2096893::l250
def l253 : List ℕ := 2619391::l248
def l254 : List ℕ := 4194271::l253
def l255 : List ℕ := 4194271::l252
def l256 : List ℕ := 2619391::l252
def l257 : List ℕ := 1048447::l244
def l258 : List ℕ := 1048573::l247
def l259 : List ℕ := 1048573::l257
def l260 : List ℕ := 867871::l244
def l261 : List ℕ := 1048447::l246
def l262 : List ℕ := 1048573::l261
def l263 : List ℕ := 2096893::l262
def l264 : List ℕ := 2096893::l260
def l265 : List ℕ := 1048573::l260
def l266 : List ℕ := 1048447::l260
def l267 : List ℕ := 524287::l244
def l268 : List ℕ := 499423::l244
def l269 : List ℕ := 524287::l230
def l270 : List ℕ := 867871::l269
def l271 : List ℕ := 867871::l268
def l272 : List ℕ := 524287::l268
def l273 : List ℕ := 131071::l229
def l274 : List ℕ := 216967::l225
def l275 : List ℕ := 216967::l273
def l276 : List ℕ := 262111::l225
def l277 : List ℕ := 262111::l275
def l278 : List ℕ := 15607::l223
def l279 : List ℕ := 16381::l224
def l280 : List ℕ := 40927::l279
def l281 : List ℕ := 40927::l278
def l282 : List ℕ := 131071::l279
def l283 : List ℕ := 216967::l282
def l284 : List ℕ := 216967::l281
def l285 : List ℕ := 249727::l282
def l286 : List ℕ := 249727::l284
def l287 : List ℕ := 131071::l281
def l288 : List ℕ := 16381::l278
def l289 : List ℕ := 40927::l224
def l290 : List ℕ := 40927::l288
def l291 : List ℕ := 8191::l223
def l292 : List ℕ := 1951::l219
def l293 : List ℕ := 2557::l220
def l294 : List ℕ := 4513::l293
def l295 : List ℕ := 4513::l292
def l296 : List ℕ := 5113::l293
def l297 : List ℕ := 8191::l296
def l298 : List ℕ := 16381::l297
def l299 : List ℕ := 16381::l295
def l300 : List ℕ := 31231::l297
def l301 : List ℕ := 31231::l299
def l302 : List ℕ := 40903::l297
def l303 : List ℕ := 40903::l301
def l304 : List ℕ := 72223::l297
def l305 : List ℕ := 72223::l303
def l306 : List ℕ := 131071::l297
def l307 : List ℕ := 131071::l305
def l308 : List ℕ := 216967::l297
def l309 : List ℕ := 216967::l307
def l310 : List ℕ := 262111::l297
def l311 : List ℕ := 262111::l309
def l312 : List ℕ := 357703::l297
def l313 : List ℕ := 357703::l311
def l314 : List ℕ := 378361::l297
def l315 : List ℕ := 378361::l313
def l316 : List ℕ := 499711::l297
def l317 : List ℕ := 499711::l315
def l318 : List ℕ := 524287::l297
def l319 : List ℕ := 867871::l318
def l320 : List ℕ := 867871::l317
def l321 : List ℕ := 524287::l317
def l322 : List ℕ := 8191::l295
def l323 : List ℕ := 5113::l295
def l324 : List ℕ := 2557::l292
def l325 : List ℕ := 1279::l219
def l326 : List ℕ := 733::l206
def l327 : List ℕ := 367::l203
def l328 : List ℕ := 61::l192
def l329 : List ℕ := 73::l196
def l330 : List ℕ := 127::l329
def l331 : List ℕ := 229::l330
def l332 : List ℕ := 229::l328
def l333 : List ℕ := 367::l330
def l334 : List ℕ := 367::l332
def l335 : List ℕ := 619::l330
def l336 : List ℕ := 619::l334
def l337 : List ℕ := 919::l330
def l338 : List ℕ := 919::l336
def l339 : List ℕ := 991::l330
def l340 : List ℕ := 991::l338
def l341 : List ℕ := 1279::l330
def l342 : List ℕ := 1279::l340
def l343 : List ℕ := 1459::l330
def l344 : List ℕ := 1459::l342
def l345 : List ℕ := 1471::l330
def l346 : List ℕ := 1471::l344
def l347 : List ℕ := 2539::l330
def l348 : List ℕ := 2539::l346
def l349 : List ℕ := 2851::l330
def l350 : List ℕ := 2851::l348
def l351 : List ℕ := 3967::l330
def l352 : List ℕ := 5119::l351
def l353 : List ℕ := 5119::l350
def l354 : List ℕ := 5839::l351
def l355 : List ℕ := 5839::l353
def l356 : List ℕ := 7933::l351
def l357 : List ℕ := 8191::l356
def l358 : List ℕ := 8191::l355
def l359 : List ℕ := 9343::l356
def l360 : List ℕ := 9343::l358
def l361 : List ℕ := 10159::l356
def l362 : List ℕ := 10159::l360
def l363 : List ℕ := 18541::l356
def l364 : List ℕ := 18541::l362
def l365 : List ℕ := 20479::l356
def l366 : List ℕ := 20479::l364
def l367 : List ℕ := 26863::l356
def l368 : List ℕ := 26863::l366
def l369 : List ℕ := 29209::l356
def l370 : List ℕ := 29209::l368
def l371 : List ℕ := 40639::l356
def l372 : List ℕ := 40639::l370
def l373 : List ℕ := 63463::l356
def l374 : List ℕ := 63463::l372
def l375 : List ℕ := 74167::l356
def l376 : List ℕ := 74167::l374
def l377 : List ℕ := 81919::l356
def l378 : List ℕ := 81919::l376
def l379 : List ℕ := 94207::l356
def l380 : List ℕ := 94207::l378
def l381 : List ℕ := 131071::l356
def l382 : List ℕ := 149503::l381
def l383 : List ℕ := 149503::l380
def l384 : List ℕ := 235519::l381
def l385 : List ℕ := 235519::l383
def l386 : List ℕ := 429823::l381
def l387 : List ℕ := 524287::l386
def l388 : List ℕ := 524287::l385
def l389 : List ℕ := 429823::l385
def l390 : List ℕ := 524287::l381
def l391 : List ℕ := 741679::l390
def l392 : List ℕ := 741679::l389
def l393 : List ℕ := 942079::l390
def l394 : List ℕ := 942079::l392
def l395 : List ℕ := 1015423::l390
def l396 : List ℕ := 1048573::l395
def l397 : List ℕ := 1074559::l396
def l398 : List ℕ := 1074559::l394
def l399 : List ℕ := 1048573::l394
def l400 : List ℕ := 1074559::l395
def l401 : List ℕ := 1074559::l399
def l402 : List ℕ := 1310719::l395
def l403 : List ℕ := 1310719::l401
def l404 : List ℕ := 1015423::l394
def l405 : List ℕ := 1048573::l390
def l406 : List ℕ := 1074559::l405
def l407 : List ℕ := 1074559::l404
def l408 : List ℕ := 1158217::l405
def l409 : List ℕ := 1158217::l407
def l410 : List ℕ := 1048573::l404
def l411 : List ℕ := 524287::l389
def l412 : List ℕ := 131071::l380
def l413 : List ℕ := 149503::l356
def l414 : List ℕ := 149503::l412
def l415 : List ℕ := 7933::l355
def l416 : List ℕ := 8191::l351
def l417 : List ℕ := 9343::l416
def l418 : List ℕ := 9343::l415
def l419 : List ℕ := 10159::l416
def l420 : List ℕ := 10159::l418
def l421 : List ℕ := 16381::l416
def l422 : List ℕ := 16381::l420
def l423 : List ℕ := 18541::l416
def l424 : List ℕ := 18541::l422
def l425 : List ℕ := 20479::l416
def l426 : List ℕ := 20479::l424
def l427 : List ℕ := 26863::l416
def l428 : List ℕ := 26863::l426
def l429 : List ℕ := 29209::l416
def l430 : List ℕ := 29209::l428
def l431 : List ℕ := 40639::l416
def l432 : List ℕ := 40639::l430
def l433 : List ℕ := 74167::l416
def l434 : List ℕ := 81919::l433
def l435 : List ℕ := 81919::l432
def l436 : List ℕ := 94207::l433
def l437 : List ℕ := 94207::l435
def l438 : List ℕ := 126943::l433
def l439 : List ℕ := 126943::l437
def l440 : List ℕ := 131071::l433
def l441 : List ℕ := 131071::l439
def l442 : List ℕ := 163819::l433
def l443 : List ℕ := 163819::l441
def l444 : List ℕ := 235519::l433
def l445 : List ℕ := 235519::l443
def l446 : List ℕ := 262111::l433
def l447 : List ℕ := 262111::l445
def l448 : List ℕ := 524287::l433
def l449 : List ℕ := 912409::l448
def l450 : List ℕ := 912409::l447
def l451 : List ℕ := 942079::l448
def l452 : List ℕ := 942079::l450
def l453 : List ℕ := 1048447::l448
def l454 : List ℕ := 1048573::l453
def l455 : List ℕ := 1048573::l452
def l456 : List ℕ := 1310719::l453
def l457 : List ℕ := 1310719::l455
def l458 : List ℕ := 2031103::l453
def l459 : List ℕ := 2031103::l457
def l460 : List ℕ := 2096893::l453
def l461 : List ℕ := 2096893::l459
def l462 : List ℕ := 5077759::l453
def l463 : List ℕ := 5077759::l461
def l464 : List ℕ := 14598559::l453
def l465 : List ℕ := 14598559::l463
def l466 : List ℕ := 16777183::l453
def l467 : List ℕ := 16777183::l465
def l468 : List ℕ := 1048447::l452
def l469 : List ℕ := 524287::l447
def l470 : List ℕ := 74167::l432
def l471 : List ℕ := 81919::l416
def l472 : List ℕ := 94207::l471
def l473 : List ℕ := 94207::l470
def l474 : List ℕ := 126943::l471
def l475 : List ℕ := 126943::l473
def l476 : List ℕ := 131071::l471
def l477 : List ℕ := 131071::l475
def l478 : List ℕ := 149503::l471
def l479 : List ℕ := 149503::l477
def l480 : List ℕ := 262111::l471
def l481 : List ℕ := 262111::l479
def l482 : List ℕ := 429823::l471
def l483 : List ℕ := 429823::l481
def l484 : List ℕ := 524287::l471
def l485 : List ℕ := 655351::l484
def l486 : List ℕ := 655351::l483
def l487 : List ℕ := 1048447::l484
def l488 : List ℕ := 1048573::l487
def l489 : List ℕ := 2031103::l488
def l490 : List ℕ := 2031103::l486
def l491 : List ℕ := 2096893::l488
def l492 : List ℕ := 2096893::l490
def l493 : List ℕ := 2991103::l488
def l494 : List ℕ := 11960173::l493
def l495 : List ℕ := 11960173::l492
def l496 : List ℕ := 2991103::l492
def l497 : List ℕ := 1048573::l486
def l498 : List ℕ := 2031103::l487
def l499 : List ℕ := 2031103::l497
def l500 : List ℕ := 1048447::l486
def l501 : List ℕ := 524287::l483
def l502 : List ℕ := 81919::l470
def l503 : List ℕ := 94207::l416
def l504 : List ℕ := 126943::l503
def l505 : List ℕ := 126943::l502
def l506 : List ℕ := 131071::l503
def l507 : List ℕ := 131071::l505
def l508 : List ℕ := 149503::l503
def l509 : List ℕ := 149503::l507
def l510 : List ℕ := 163819::l503
def l511 : List ℕ := 163819::l509
def l512 : List ℕ := 262111::l503
def l513 : List ℕ := 524221::l512
def l514 : List ℕ := 524221::l511
def l515 : List ℕ := 524287::l512
def l516 : List ℕ := 741679::l515
def l517 : List ℕ := 741679::l514
def l518 : List ℕ := 1048573::l515
def l519 : List ℕ := 1048573::l517
def l520 : List ℕ := 1310719::l515
def l521 : List ℕ := 1310719::l519
def l522 : List ℕ := 2031103::l515
def l523 : List ℕ := 2031103::l521
def l524 : List ℕ := 5077759::l515
def l525 : List ℕ := 5077759::l523
def l526 : List ℕ := 10076179::l515
def l527 : List ℕ := 10076179::l525
def l528 : List ℕ := 10403839::l515
def l529 : List ℕ := 10403839::l527
def l530 : List ℕ := 16121887::l515
def l531 : List ℕ := 16121887::l529
def l532 : List ℕ := 16777183::l515
def l533 : List ℕ := 16777183::l531
def l534 : List ℕ := 20968879::l515
def l535 : List ℕ := 20968879::l533
def l536 : List ℕ := 524287::l514
def l537 : List ℕ := 262111::l511
def l538 : List ℕ := 524287::l503
def l539 : List ℕ := 741679::l538
def l540 : List ℕ := 741679::l537
def l541 : List ℕ := 1048447::l538
def l542 : List ℕ := 1048447::l540
def l543 : List ℕ := 524287::l537
def l544 : List ℕ := 94207::l502
def l545 : List ℕ := 126943::l416
def l546 : List ℕ := 131071::l545
def l547 : List ℕ := 149503::l546
def l548 : List ℕ := 149503::l544
def l549 : List ℕ := 163819::l546
def l550 : List ℕ := 163819::l548
def l551 : List ℕ := 235519::l546
def l552 : List ℕ := 235519::l550
def l553 : List ℕ := 262111::l546
def l554 : List ℕ := 262111::l552
def l555 : List ℕ := 429823::l546
def l556 : List ℕ := 429823::l554
def l557 : List ℕ := 524287::l546
def l558 : List ℕ := 524287::l556
def l559 : List ℕ := 741679::l546
def l560 : List ℕ := 741679::l558
def l561 : List ℕ := 942079::l546
def l562 : List ℕ := 942079::l560
def l563 : List ℕ := 1048447::l546
def l564 : List ℕ := 1048447::l562
def l565 : List ℕ := 1074559::l546
def l566 : List ℕ := 1074559::l564
def l567 : List ℕ := 1310719::l546
def l568 : List ℕ := 1310719::l566
def l569 : List ℕ := 131071::l544
def l570 : List ℕ := 149503::l545
def l571 : List ℕ := 163819::l570
def l572 : List ℕ := 163819::l569
def l573 : List ℕ := 235519::l570
def l574 : List ℕ := 235519::l572
def l575 : List ℕ := 262111::l570
def l576 : List ℕ := 262111::l574
def l577 : List ℕ := 524287::l570
def l578 : List ℕ := 524287::l576
def l579 : List ℕ := 942079::l570
def l580 : List ℕ := 942079::l578
def l581 : List ℕ := 1048447::l570
def l582 : List ℕ := 1048447::l580
def l583 : List ℕ := 149503::l569
def l584 : List ℕ := 163819::l545
def l585 : List ℕ := 163819::l583
def l586 : List ℕ := 235519::l545
def l587 : List ℕ := 235519::l585
def l588 : List ℕ := 262111::l545
def l589 : List ℕ := 429823::l588
def l590 : List ℕ := 429823::l587
def l591 : List ℕ := 524221::l588
def l592 : List ℕ := 524221::l590
def l593 : List ℕ := 262111::l587
def l594 : List ℕ := 429823::l545
def l595 : List ℕ := 429823::l593
def l596 : List ℕ := 126943::l544
def l597 : List ℕ := 131071::l416
def l598 : List ℕ := 149503::l597
def l599 : List ℕ := 163819::l598
def l600 : List ℕ := 163819::l596
def l601 : List ℕ := 235519::l598
def l602 : List ℕ := 235519::l600
def l603 : List ℕ := 262111::l598
def l604 : List ℕ := 262111::l602
def l605 : List ℕ := 524287::l598
def l606 : List ℕ := 912409::l605
def l607 : List ℕ := 912409::l604
def l608 : List ℕ := 942079::l605
def l609 : List ℕ := 942079::l607
def l610 : List ℕ := 1048447::l605
def l611 : List ℕ := 1048447::l609
def l612 : List ℕ := 1048573::l605
def l613 : List ℕ := 1048573::l611
def l614 : List ℕ := 1310719::l605
def l615 : List ℕ := 1310719::l613
def l616 : List ℕ := 2031103::l605
def l617 : List ℕ := 2031103::l615
def l618 : List ℕ := 2621119::l605
def l619 : List ℕ := 2621119::l617
def l620 : List ℕ := 2990059::l605
def l621 : List ℕ := 2990059::l619
def l622 : List ℕ := 2991103::l605
def l623 : List ℕ := 2991103::l621
def l624 : List ℕ := 4194271::l605
def l625 : List ℕ := 4194271::l623
def l626 : List ℕ := 5077759::l605
def l627 : List ℕ := 5077759::l625
def l628 : List ℕ := 10076179::l605
def l629 : List ℕ := 10076179::l627
def l630 : List ℕ := 10403839::l605
def l631 : List ℕ := 10403839::l629
def l632 : List ℕ := 11960239::l605
def l633 : List ℕ := 11960239::l631
def l634 : List ℕ := 12058531::l605
def l635 : List ℕ := 12058531::l633
def l636 : List ℕ := 14598559::l605
def l637 : List ℕ := 14598559::l635
def l638 : List ℕ := 16121887::l605
def l639 : List ℕ := 16777183::l638
def l640 : List ℕ := 16777183::l637
def l641 : List ℕ := 16121887::l637
def l642 : List ℕ := 524287::l604
def l643 : List ℕ := 912409::l598
def l644 : List ℕ := 912409::l642
def l645 : List ℕ := 942079::l598
def l646 : List ℕ := 942079::l644
def l647 : List ℕ := 1048447::l598
def l648 : List ℕ := 1310719::l647
def l649 : List ℕ := 2031103::l648
def l650 : List ℕ := 2031103::l646
def l651 : List ℕ := 2096893::l648
def l652 : List ℕ := 2096893::l650
def l653 : List ℕ := 2991103::l648
def l654 : List ℕ := 2991103::l652
def l655 : List ℕ := 4194271::l648
def l656 : List ℕ := 10485751::l655
def l657 : List ℕ := 16121887::l656
def l658 : List ℕ := 16121887::l654
def l659 : List ℕ := 33554167::l656
def l660 : List ℕ := 33554167::l658
def l661 : List ℕ := 10485751::l654
def l662 : List ℕ := 4194271::l654
def l663 : List ℕ := 1310719::l646
def l664 : List ℕ := 2031103::l647
def l665 : List ℕ := 2096893::l664
def l666 : List ℕ := 2096893::l663
def l667 : List ℕ := 2990059::l664
def l668 : List ℕ := 2990059::l666
def l669 : List ℕ := 2031103::l663
def l670 : List ℕ := 2096893::l647
def l671 : List ℕ := 2990059::l670
def l672 : List ℕ := 2990059::l669
def l673 : List ℕ := 2991103::l670
def l674 : List ℕ := 2991103::l672
def l675 : List ℕ := 2096893::l669
def l676 : List ℕ := 1048447::l646
def l677 : List ℕ := 1310719::l598
def l678 : List ℕ := 1310719::l676
def l679 : List ℕ := 149503::l596
def l680 : List ℕ := 163819::l597
def l681 : List ℕ := 429823::l680
def l682 : List ℕ := 429823::l679
def l683 : List ℕ := 524287::l680
def l684 : List ℕ := 1048573::l683
def l685 : List ℕ := 1048573::l682
def l686 : List ℕ := 2031103::l683
def l687 : List ℕ := 2991103::l686
def l688 : List ℕ := 2991103::l685
def l689 : List ℕ := 4194271::l686
def l690 : List ℕ := 4194271::l688
def l691 : List ℕ := 2031103::l685
def l692 : List ℕ := 524287::l682
def l693 : List ℕ := 163819::l679
def l694 : List ℕ := 235519::l597
def l695 : List ℕ := 262111::l694
def l696 : List ℕ := 262111::l693
def l697 : List ℕ := 524287::l694
def l698 : List ℕ := 1048447::l697
def l699 : List ℕ := 1048573::l698
def l700 : List ℕ := 2031103::l699
def l701 : List ℕ := 2031103::l696
def l702 : List ℕ := 2096893::l699
def l703 : List ℕ := 2096893::l701
def l704 : List ℕ := 1048573::l696
def l705 : List ℕ := 1048447::l696
def l706 : List ℕ := 524287::l696
def l707 : List ℕ := 235519::l693
def l708 : List ℕ := 262111::l597
def l709 : List ℕ := 429823::l708
def l710 : List ℕ := 524221::l709
def l711 : List ℕ := 524221::l707
def l712 : List ℕ := 524287::l709
def l713 : List ℕ := 1048573::l712
def l714 : List ℕ := 1048573::l711
def l715 : List ℕ := 1310719::l712
def l716 : List ℕ := 1310719::l714
def l717 : List ℕ := 2031103::l712
def l718 : List ℕ := 2031103::l716
def l719 : List ℕ := 3438583::l712
def l720 : List ℕ := 4194271::l719
def l721 : List ℕ := 4194271::l718
def l722 : List ℕ := 3438583::l718
def l723 : List ℕ := 524287::l711
def l724 : List ℕ := 429823::l707
def l725 : List ℕ := 524221::l708
def l726 : List ℕ := 524287::l725
def l727 : List ℕ := 741679::l726
def l728 : List ℕ := 741679::l724
def l729 : List ℕ := 912409::l726
def l730 : List ℕ := 912409::l728
def l731 : List ℕ := 942079::l726
def l732 : List ℕ := 942079::l730
def l733 : List ℕ := 1048573::l726
def l734 : List ℕ := 1074559::l733
def l735 : List ℕ := 1074559::l732
def l736 : List ℕ := 1310719::l733
def l737 : List ℕ := 1310719::l735
def l738 : List ℕ := 2031103::l733
def l739 : List ℕ := 2031103::l737
def l740 : List ℕ := 2991103::l733
def l741 : List ℕ := 2991103::l739
def l742 : List ℕ := 4194271::l733
def l743 : List ℕ := 4194271::l741
def l744 : List ℕ := 5077759::l733
def l745 : List ℕ := 5077759::l743
def l746 : List ℕ := 10076179::l733
def l747 : List ℕ := 10076179::l745
def l748 : List ℕ := 10403839::l733
def l749 : List ℕ := 12058531::l748
def l750 : List ℕ := 12058531::l747
def l751 : List ℕ := 10403839::l747
def l752 : List ℕ := 12058531::l733
def l753 : List ℕ := 12058531::l751
def l754 : List ℕ := 14598559::l733
def l755 : List ℕ := 14598559::l753
def l756 : List ℕ := 16121887::l733
def l757 : List ℕ := 16121887::l755
def l758 : List ℕ := 1048573::l732
def l759 : List ℕ := 1074559::l726
def l760 : List ℕ := 1074559::l758
def l761 : List ℕ := 1310719::l726
def l762 : List ℕ := 2031103::l761
def l763 : List ℕ := 2031103::l760
def l764 : List ℕ := 2991103::l761
def l765 : List ℕ := 2991103::l763
def l766 : List ℕ := 4194271::l761
def l767 : List ℕ := 10485751::l766
def l768 : List ℕ := 10485751::l765
def l769 : List ℕ := 16121887::l766
def l770 : List ℕ := 16121887::l768
def l771 : List ℕ := 16777183::l766
def l772 : List ℕ := 16777183::l770
def l773 : List ℕ := 4194271::l765
def l774 : List ℕ := 10485751::l761
def l775 : List ℕ := 10485751::l773
def l776 : List ℕ := 1310719::l760
def l777 : List ℕ := 2031103::l726
def l778 : List ℕ := 2991103::l777
def l779 : List ℕ := 2991103::l776
def l780 : List ℕ := 4194271::l777
def l781 : List ℕ := 4194271::l779
def l782 : List ℕ := 2031103::l776
def l783 : List ℕ := 2991103::l726
def l784 : List ℕ := 2991103::l782
def l785 : List ℕ := 524287::l724
def l786 : List ℕ := 524221::l724
def l787 : List ℕ := 524287::l708
def l788 : List ℕ := 741679::l787
def l789 : List ℕ := 741679::l786
def l790 : List ℕ := 912409::l787
def l791 : List ℕ := 912409::l789
def l792 : List ℕ := 942079::l787
def l793 : List ℕ := 942079::l791
def l794 : List ℕ := 1048573::l787
def l795 : List ℕ := 1074559::l794
def l796 : List ℕ := 1074559::l793
def l797 : List ℕ := 1310719::l794
def l798 : List ℕ := 2031103::l797
def l799 : List ℕ := 2031103::l796
def l800 : List ℕ := 1310719::l796
def l801 : List ℕ := 1048573::l793
def l802 : List ℕ := 1074559::l787
def l803 : List ℕ := 1074559::l801
def l804 : List ℕ := 524287::l786
def l805 : List ℕ := 262111::l707
def l806 : List ℕ := 429823::l597
def l807 : List ℕ := 524287::l806
def l808 : List ℕ := 1048447::l807
def l809 : List ℕ := 1048573::l808
def l810 : List ℕ := 1310719::l809
def l811 : List ℕ := 1310719::l805
def l812 : List ℕ := 1048573::l805
def l813 : List ℕ := 1048447::l805
def l814 : List ℕ := 524287::l805
def l815 : List ℕ := 429823::l805
def l816 : List ℕ := 524287::l597
def l817 : List ℕ := 741679::l816
def l818 : List ℕ := 741679::l815
def l819 : List ℕ := 912409::l816
def l820 : List ℕ := 912409::l818
def l821 : List ℕ := 942079::l816
def l822 : List ℕ := 942079::l820
def l823 : List ℕ := 1048447::l816
def l824 : List ℕ := 1048447::l822
def l825 : List ℕ := 524287::l815
def l826 : List ℕ := 131071::l596
def l827 : List ℕ := 149503::l416
def l828 : List ℕ := 163819::l827
def l829 : List ℕ := 163819::l826
def l830 : List ℕ := 235519::l827
def l831 : List ℕ := 235519::l829
def l832 : List ℕ := 262111::l827
def l833 : List ℕ := 524221::l832
def l834 : List ℕ := 524287::l833
def l835 : List ℕ := 912409::l834
def l836 : List ℕ := 912409::l831
def l837 : List ℕ := 942079::l834
def l838 : List ℕ := 942079::l836
def l839 : List ℕ := 1048573::l834
def l840 : List ℕ := 1048573::l838
def l841 : List ℕ := 524287::l831
def l842 : List ℕ := 524221::l831
def l843 : List ℕ := 262111::l831
def l844 : List ℕ := 149503::l826
def l845 : List ℕ := 163819::l416
def l846 : List ℕ := 163819::l844
def l847 : List ℕ := 235519::l416
def l848 : List ℕ := 235519::l846
def l849 : List ℕ := 262111::l416
def l850 : List ℕ := 262111::l848
def l851 : List ℕ := 8191::l415
def l852 : List ℕ := 9343::l351
def l853 : List ℕ := 10159::l852
def l854 : List ℕ := 10159::l851
def l855 : List ℕ := 20479::l852
def l856 : List ℕ := 20479::l854
def l857 : List ℕ := 29209::l852
def l858 : List ℕ := 29209::l856
def l859 : List ℕ := 40639::l852
def l860 : List ℕ := 40639::l858
def l861 : List ℕ := 81919::l852
def l862 : List ℕ := 94207::l861
def l863 : List ℕ := 94207::l860
def l864 : List ℕ := 126943::l861
def l865 : List ℕ := 131071::l864
def l866 : List ℕ := 524287::l865
def l867 : List ℕ := 655351::l866
def l868 : List ℕ := 1048573::l867
def l869 : List ℕ := 1048573::l863
def l870 : List ℕ := 2991103::l867
def l871 : List ℕ := 2991103::l869
def l872 : List ℕ := 3438223::l867
def l873 : List ℕ := 3438223::l871
def l874 : List ℕ := 4194271::l867
def l875 : List ℕ := 5242807::l874
def l876 : List ℕ := 5242807::l873
def l877 : List ℕ := 16248703::l874
def l878 : List ℕ := 16248703::l876
def l879 : List ℕ := 4194271::l873
def l880 : List ℕ := 5242807::l867
def l881 : List ℕ := 10485613::l880
def l882 : List ℕ := 10485613::l879
def l883 : List ℕ := 5242807::l879
def l884 : List ℕ := 655351::l863
def l885 : List ℕ := 524287::l863
def l886 : List ℕ := 131071::l863
def l887 : List ℕ := 126943::l863
def l888 : List ℕ := 81919::l860
def l889 : List ℕ := 94207::l852
def l890 : List ℕ := 94207::l888
def l891 : List ℕ := 9343::l851
def l892 : List ℕ := 10159::l351
def l893 : List ℕ := 10159::l891
def l894 : List ℕ := 18541::l351
def l895 : List ℕ := 18541::l893
def l896 : List ℕ := 3967::l350
def l897 : List ℕ := 5119::l330
def l898 : List ℕ := 7873::l897
def l899 : List ℕ := 7873::l896
def l900 : List ℕ := 8191::l897
def l901 : List ℕ := 9343::l900
def l902 : List ℕ := 9343::l899
def l903 : List ℕ := 16381::l900
def l904 : List ℕ := 18541::l903
def l905 : List ℕ := 18541::l902
def l906 : List ℕ := 26863::l903
def l907 : List ℕ := 26863::l905
def l908 : List ℕ := 45631::l903
def l909 : List ℕ := 45631::l907
def l910 : List ℕ := 63487::l903
def l911 : List ℕ := 63487::l909
def l912 : List ℕ := 74167::l903
def l913 : List ℕ := 74167::l911
def l914 : List ℕ := 94207::l903
def l915 : List ℕ := 94207::l913
def l916 : List ℕ := 131071::l903
def l917 : List ℕ := 149503::l916
def l918 : List ℕ := 149503::l915
def l919 : List ℕ := 253951::l916
def l920 : List ℕ := 429823::l919
def l921 : List ℕ := 429823::l918
def l922 : List ℕ := 470947::l919
def l923 : List ℕ := 470947::l921
def l924 : List ℕ := 507901::l919
def l925 : List ℕ := 507901::l923
def l926 : List ℕ := 524287::l919
def l927 : List ℕ := 524287::l925
def l928 : List ℕ := 2620927::l919
def l929 : List ℕ := 2991103::l928
def l930 : List ℕ := 2991103::l927
def l931 : List ℕ := 4194271::l928
def l932 : List ℕ := 4194271::l930
def l933 : List ℕ := 8126431::l928
def l934 : List ℕ := 12058531::l933
def l935 : List ℕ := 12058531::l932
def l936 : List ℕ := 16252861::l933
def l937 : List ℕ := 16252861::l935
def l938 : List ℕ := 33292033::l933
def l939 : List ℕ := 33292033::l937
def l940 : List ℕ := 33548287::l933
def l941 : List ℕ := 33548287::l939
def l942 : List ℕ := 38273023::l933
def l943 : List ℕ := 38273023::l941
def l944 : List ℕ := 65011447::l933
def l945 : List ℕ := 65011447::l943
def l946 : List ℕ := 66572383::l933
def l947 : List ℕ := 66572383::l945
def l948 : List ℕ := 67108351::l933
def l949 : List ℕ := 67108351::l947
def l950 : List ℕ := 153064063::l933
def l951 : List ℕ := 153064063::l949
def l952 : List ℕ := 260045791::l933
def l953 : List ℕ := 303792127::l952
def l954 : List ℕ := 303792127::l951
def l955 : List ℕ := 260045791::l951
def l956 : List ℕ := 8126431::l932
def l957 : List ℕ := 2620927::l927
def l958 : List ℕ := 2991103::l919
def l959 : List ℕ := 4194271::l958
def l960 : List ℕ := 4194271::l957
def l961 : List ℕ := 8126431::l958
def l962 : List ℕ := 16252861::l961
def l963 : List ℕ := 16252861::l960
def l964 : List ℕ := 23928823::l961
def l965 : List ℕ := 23928823::l963
def l966 : List ℕ := 33548287::l961
def l967 : List ℕ := 33548287::l965
def l968 : List ℕ := 8126431::l960
def l969 : List ℕ := 2991103::l957
def l970 : List ℕ := 4194271::l919
def l971 : List ℕ := 5200903::l970
def l972 : List ℕ := 5200903::l969
def l973 : List ℕ := 7535167::l970
def l974 : List ℕ := 8126431::l973
def l975 : List ℕ := 8126431::l972
def l976 : List ℕ := 7535167::l972
def l977 : List ℕ := 8126431::l970
def l978 : List ℕ := 16252861::l977
def l979 : List ℕ := 16252861::l976
def l980 : List ℕ := 8126431::l976
def l981 : List ℕ := 4194271::l969
def l982 : List ℕ := 5200903::l919
def l983 : List ℕ := 5200903::l981
def l984 : List ℕ := 7535167::l919
def l985 : List ℕ := 8126431::l984
def l986 : List ℕ := 8126431::l983
def l987 : List ℕ := 7535167::l983
def l988 : List ℕ := 253951::l918
def l989 : List ℕ := 362203::l916
def l990 : List ℕ := 362203::l988
def l991 : List ℕ := 429823::l916
def l992 : List ℕ := 524287::l991
def l993 : List ℕ := 1048573::l992
def l994 : List ℕ := 1048573::l990
def l995 : List ℕ := 2620927::l992
def l996 : List ℕ := 2620927::l994
def l997 : List ℕ := 3438583::l992
def l998 : List ℕ := 3438583::l996
def l999 : List ℕ := 4194271::l992
def l1000 : List ℕ := 4194271::l998
def l1001 : List ℕ := 5200903::l992
def l1002 : List ℕ := 5200903::l1000
def l1003 : List ℕ := 524287::l990
def l1004 : List ℕ := 429823::l990
def l1005 : List ℕ := 470947::l916
def l1006 : List ℕ := 524287::l1005
def l1007 : List ℕ := 574801::l1006
def l1008 : List ℕ := 574801::l1004
def l1009 : List ℕ := 1048573::l1006
def l1010 : List ℕ := 1048573::l1008
def l1011 : List ℕ := 4194271::l1006
def l1012 : List ℕ := 16249951::l1011
def l1013 : List ℕ := 16249951::l1010
def l1014 : List ℕ := 16777183::l1011
def l1015 : List ℕ := 16777183::l1013
def l1016 : List ℕ := 4194271::l1010
def l1017 : List ℕ := 524287::l1004
def l1018 : List ℕ := 470947::l1004
def l1019 : List ℕ := 524287::l916
def l1020 : List ℕ := 574801::l1019
def l1021 : List ℕ := 574801::l1018
def l1022 : List ℕ := 730111::l1019
def l1023 : List ℕ := 1048573::l1022
def l1024 : List ℕ := 2620927::l1023
def l1025 : List ℕ := 2620927::l1021
def l1026 : List ℕ := 4194271::l1023
def l1027 : List ℕ := 4194271::l1025
def l1028 : List ℕ := 5200903::l1023
def l1029 : List ℕ := 5200903::l1027
def l1030 : List ℕ := 1048573::l1021
def l1031 : List ℕ := 730111::l1021
def l1032 : List ℕ := 1048573::l1019
def l1033 : List ℕ := 1048573::l1031
def l1034 : List ℕ := 524287::l1018
def l1035 : List ℕ := 131071::l915
def l1036 : List ℕ := 149503::l903
def l1037 : List ℕ := 149503::l1035
def l1038 : List ℕ := 16381::l902
def l1039 : List ℕ := 18541::l900
def l1040 : List ℕ := 45631::l1039
def l1041 : List ℕ := 45631::l1038
def l1042 : List ℕ := 63487::l1039
def l1043 : List ℕ := 94207::l1042
def l1044 : List ℕ := 94207::l1041
def l1045 : List ℕ := 131071::l1042
def l1046 : List ℕ := 131071::l1044
def l1047 : List ℕ := 262111::l1042
def l1048 : List ℕ := 262111::l1046
def l1049 : List ℕ := 470947::l1042
def l1050 : List ℕ := 470947::l1048
def l1051 : List ℕ := 63487::l1041
def l1052 : List ℕ := 94207::l1039
def l1053 : List ℕ := 131071::l1052
def l1054 : List ℕ := 131071::l1051
def l1055 : List ℕ := 253951::l1052
def l1056 : List ℕ := 262111::l1055
def l1057 : List ℕ := 262111::l1054
def l1058 : List ℕ := 507901::l1055
def l1059 : List ℕ := 507901::l1057
def l1060 : List ℕ := 524287::l1055
def l1061 : List ℕ := 1048447::l1060
def l1062 : List ℕ := 1048573::l1061
def l1063 : List ℕ := 1048573::l1059
def l1064 : List ℕ := 1048447::l1059
def l1065 : List ℕ := 524287::l1059
def l1066 : List ℕ := 253951::l1054
def l1067 : List ℕ := 94207::l1051
def l1068 : List ℕ := 131071::l1039
def l1069 : List ℕ := 253951::l1068
def l1070 : List ℕ := 262111::l1069
def l1071 : List ℕ := 470947::l1070
def l1072 : List ℕ := 470947::l1067
def l1073 : List ℕ := 507901::l1070
def l1074 : List ℕ := 507901::l1072
def l1075 : List ℕ := 524221::l1070
def l1076 : List ℕ := 524287::l1075
def l1077 : List ℕ := 524287::l1074
def l1078 : List ℕ := 524221::l1074
def l1079 : List ℕ := 524287::l1070
def l1080 : List ℕ := 1048573::l1079
def l1081 : List ℕ := 2373247::l1080
def l1082 : List ℕ := 2620927::l1081
def l1083 : List ℕ := 2620927::l1078
def l1084 : List ℕ := 4194271::l1081
def l1085 : List ℕ := 4194271::l1083
def l1086 : List ℕ := 2373247::l1078
def l1087 : List ℕ := 2620927::l1080
def l1088 : List ℕ := 2620927::l1086
def l1089 : List ℕ := 1048573::l1078
def l1090 : List ℕ := 2373247::l1079
def l1091 : List ℕ := 2620927::l1090
def l1092 : List ℕ := 2620927::l1089
def l1093 : List ℕ := 2373247::l1089
def l1094 : List ℕ := 524287::l1078
def l1095 : List ℕ := 262111::l1067
def l1096 : List ℕ := 470947::l1069
def l1097 : List ℕ := 507901::l1096
def l1098 : List ℕ := 507901::l1095
def l1099 : List ℕ := 524287::l1096
def l1100 : List ℕ := 1048447::l1099
def l1101 : List ℕ := 1048573::l1100
def l1102 : List ℕ := 1048573::l1098
def l1103 : List ℕ := 1048447::l1098
def l1104 : List ℕ := 524287::l1098
def l1105 : List ℕ := 470947::l1095
def l1106 : List ℕ := 507901::l1069
def l1107 : List ℕ := 524287::l1106
def l1108 : List ℕ := 1048447::l1107
def l1109 : List ℕ := 1048573::l1108
def l1110 : List ℕ := 1048573::l1105
def l1111 : List ℕ := 1048447::l1105
def l1112 : List ℕ := 524287::l1105
def l1113 : List ℕ := 507901::l1105
def l1114 : List ℕ := 524287::l1069
def l1115 : List ℕ := 1048447::l1114
def l1116 : List ℕ := 1048447::l1113
def l1117 : List ℕ := 524287::l1113
def l1118 : List ℕ := 253951::l1067
def l1119 : List ℕ := 262111::l1068
def l1120 : List ℕ := 470947::l1119
def l1121 : List ℕ := 470947::l1118
def l1122 : List ℕ := 524221::l1119
def l1123 : List ℕ := 524221::l1121
def l1124 : List ℕ := 262111::l1118
def l1125 : List ℕ := 131071::l1067
def l1126 : List ℕ := 253951::l1039
def l1127 : List ℕ := 253951::l1125
def l1128 : List ℕ := 18541::l1038
def l1129 : List ℕ := 26863::l900
def l1130 : List ℕ := 26863::l1128
def l1131 : List ℕ := 45631::l900
def l1132 : List ℕ := 45631::l1130
def l1133 : List ℕ := 63487::l900
def l1134 : List ℕ := 74167::l1133
def l1135 : List ℕ := 74167::l1132
def l1136 : List ℕ := 63487::l1132
def l1137 : List ℕ := 74167::l900
def l1138 : List ℕ := 74167::l1136
def l1139 : List ℕ := 94207::l900
def l1140 : List ℕ := 94207::l1138
def l1141 : List ℕ := 8191::l899
def l1142 : List ℕ := 5119::l896
def l1143 : List ℕ := 5839::l330
def l1144 : List ℕ := 7873::l1143
def l1145 : List ℕ := 7873::l1142
def l1146 : List ℕ := 8191::l1143
def l1147 : List ℕ := 11677::l1146
def l1148 : List ℕ := 16381::l1147
def l1149 : List ℕ := 16381::l1145
def l1150 : List ℕ := 45631::l1147
def l1151 : List ℕ := 45631::l1149
def l1152 : List ℕ := 63487::l1147
def l1153 : List ℕ := 63487::l1151
def l1154 : List ℕ := 94207::l1147
def l1155 : List ℕ := 94207::l1153
def l1156 : List ℕ := 131071::l1147
def l1157 : List ℕ := 253951::l1156
def l1158 : List ℕ := 253951::l1155
def l1159 : List ℕ := 262111::l1156
def l1160 : List ℕ := 262111::l1158
def l1161 : List ℕ := 362203::l1156
def l1162 : List ℕ := 362203::l1160
def l1163 : List ℕ := 524287::l1156
def l1164 : List ℕ := 723973::l1163
def l1165 : List ℕ := 723973::l1162
def l1166 : List ℕ := 730111::l1163
def l1167 : List ℕ := 730111::l1165
def l1168 : List ℕ := 1048447::l1163
def l1169 : List ℕ := 1048573::l1168
def l1170 : List ℕ := 1048573::l1167
def l1171 : List ℕ := 2096893::l1168
def l1172 : List ℕ := 2991103::l1171
def l1173 : List ℕ := 4194271::l1172
def l1174 : List ℕ := 4194271::l1170
def l1175 : List ℕ := 2991103::l1170
def l1176 : List ℕ := 2096893::l1170
def l1177 : List ℕ := 1048447::l1167
def l1178 : List ℕ := 524287::l1162
def l1179 : List ℕ := 131071::l1155
def l1180 : List ℕ := 253951::l1147
def l1181 : List ℕ := 253951::l1179
def l1182 : List ℕ := 11677::l1145
def l1183 : List ℕ := 16381::l1146
def l1184 : List ℕ := 45631::l1183
def l1185 : List ℕ := 45631::l1182
def l1186 : List ℕ := 63487::l1183
def l1187 : List ℕ := 94207::l1186
def l1188 : List ℕ := 131071::l1187
def l1189 : List ℕ := 524287::l1188
def l1190 : List ℕ := 524287::l1185
def l1191 : List ℕ := 131071::l1185
def l1192 : List ℕ := 94207::l1185
def l1193 : List ℕ := 63487::l1185
def l1194 : List ℕ := 16381::l1182
def l1195 : List ℕ := 8191::l1145
def l1196 : List ℕ := 5839::l1142
def l1197 : List ℕ := 7129::l330
def l1198 : List ℕ := 8191::l1197
def l1199 : List ℕ := 9343::l1198
def l1200 : List ℕ := 9343::l1196
def l1201 : List ℕ := 8191::l1196
def l1202 : List ℕ := 7129::l1196
def l1203 : List ℕ := 7873::l330
def l1204 : List ℕ := 8191::l1203
def l1205 : List ℕ := 9343::l1204
def l1206 : List ℕ := 16381::l1205
def l1207 : List ℕ := 16381::l1202
def l1208 : List ℕ := 20479::l1205
def l1209 : List ℕ := 20479::l1207
def l1210 : List ℕ := 62983::l1205
def l1211 : List ℕ := 81919::l1210
def l1212 : List ℕ := 81919::l1209
def l1213 : List ℕ := 94207::l1210
def l1214 : List ℕ := 131071::l1213
def l1215 : List ℕ := 131071::l1212
def l1216 : List ℕ := 94207::l1212
def l1217 : List ℕ := 131071::l1210
def l1218 : List ℕ := 163819::l1217
def l1219 : List ℕ := 163819::l1216
def l1220 : List ℕ := 186859::l1217
def l1221 : List ℕ := 186859::l1219
def l1222 : List ℕ := 235519::l1217
def l1223 : List ℕ := 235519::l1221
def l1224 : List ℕ := 262111::l1217
def l1225 : List ℕ := 262111::l1223
def l1226 : List ℕ := 131071::l1216
def l1227 : List ℕ := 62983::l1209
def l1228 : List ℕ := 81919::l1205
def l1229 : List ℕ := 94207::l1228
def l1230 : List ℕ := 131071::l1229
def l1231 : List ℕ := 262111::l1230
def l1232 : List ℕ := 262111::l1227
def l1233 : List ℕ := 524287::l1230
def l1234 : List ℕ := 655351::l1233
def l1235 : List ℕ := 655351::l1232
def l1236 : List ℕ := 524287::l1232
def l1237 : List ℕ := 131071::l1227
def l1238 : List ℕ := 94207::l1227
def l1239 : List ℕ := 81919::l1227
def l1240 : List ℕ := 94207::l1205
def l1241 : List ℕ := 131071::l1240
def l1242 : List ℕ := 163819::l1241
def l1243 : List ℕ := 163819::l1239
def l1244 : List ℕ := 186859::l1241
def l1245 : List ℕ := 186859::l1243
def l1246 : List ℕ := 131071::l1239
def l1247 : List ℕ := 94207::l1239
def l1248 : List ℕ := 9343::l1202
def l1249 : List ℕ := 16381::l1204
def l1250 : List ℕ := 20479::l1249
def l1251 : List ℕ := 20479::l1248
def l1252 : List ℕ := 16381::l1248
def l1253 : List ℕ := 8191::l1202
def l1254 : List ℕ := 7873::l1202
def l1255 : List ℕ := 8191::l330
def l1256 : List ℕ := 9343::l1255
def l1257 : List ℕ := 10159::l1256
def l1258 : List ℕ := 16381::l1257
def l1259 : List ℕ := 16381::l1254
def l1260 : List ℕ := 10159::l1254
def l1261 : List ℕ := 16381::l1256
def l1262 : List ℕ := 20479::l1261
def l1263 : List ℕ := 20479::l1260
def l1264 : List ℕ := 29209::l1261
def l1265 : List ℕ := 29209::l1263
def l1266 : List ℕ := 16381::l1260
def l1267 : List ℕ := 9343::l1254
def l1268 : List ℕ := 10159::l1255
def l1269 : List ℕ := 10159::l1267
def l1270 : List ℕ := 16381::l1255
def l1271 : List ℕ := 18541::l1270
def l1272 : List ℕ := 18541::l1269
def l1273 : List ℕ := 16381::l1269
def l1274 : List ℕ := 8191::l1254
def l1275 : List ℕ := 127::l328
def l1276 : List ℕ := 73::l328
def l1277 : List ℕ := 37::l192
def l1278 : List ℕ := 31::l192
def l1279 : List ℕ := 23::l192
def l1280 : List ℕ := 29::l193
def l1281 : List ℕ := 31::l1280
def l1282 : List ℕ := 37::l1281
def l1283 : List ℕ := 61::l1282
def l1284 : List ℕ := 73::l1283
def l1285 : List ℕ := 127::l1284
def l1286 : List ℕ := 127::l1279
def l1287 : List ℕ := 463::l1284
def l1288 : List ℕ := 463::l1286
def l1289 : List ℕ := 487::l1284
def l1290 : List ℕ := 487::l1288
def l1291 : List ℕ := 1951::l1284
def l1292 : List ℕ := 8191::l1291
def l1293 : List ℕ := 8191::l1290
def l1294 : List ℕ := 8467::l1291
def l1295 : List ℕ := 8467::l1293
def l1296 : List ℕ := 9343::l1291
def l1297 : List ℕ := 9343::l1295
def l1298 : List ℕ := 1951::l1290
def l1299 : List ℕ := 73::l1279
def l1300 : List ℕ := 61::l1279
def l1301 : List ℕ := 37::l1279
def l1302 : List ℕ := 31::l1279
def l1303 : List ℕ := 29::l1279
def l1304 : List ℕ := 31::l193
def l1305 : List ℕ := 37::l1304
def l1306 : List ℕ := 47::l1305
def l1307 : List ℕ := 61::l1306
def l1308 : List ℕ := 73::l1307
def l1309 : List ℕ := 127::l1308
def l1310 : List ℕ := 487::l1309
def l1311 : List ℕ := 751::l1310
def l1312 : List ℕ := 1279::l1311
def l1313 : List ℕ := 1279::l1303
def l1314 : List ℕ := 751::l1303
def l1315 : List ℕ := 487::l1303
def l1316 : List ℕ := 127::l1303
def l1317 : List ℕ := 73::l1303
def l1318 : List ℕ := 61::l1303
def l1319 : List ℕ := 47::l1303
def l1320 : List ℕ := 37::l1303
def l1321 : List ℕ := 31::l1303
def l1322 : List ℕ := 19::l192
def l1323 : List ℕ := 3::l1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c0 : K l6 l1 33 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1 : K l8 l7 33 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c2 : K l10 l9 33 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c3 : K l12 l11 65 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c4 : K l14 l13 65 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c5 : K l16 l15 129 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c6 : K l18 l17 257 := page (size:=145) (bits:=0x24f319fa1bf812e60479989fc12e9811e6412e9811e66a27b04ba9811ea6a412ea9811ea02399a808e6919fa1bf812e9f6e96b0f3808e660239a60239a60f3808e0bf9982fe66023a6803e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c7 : K l22 l19 513 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c8 : K l24 l23 513 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c9 : K l26 l25 1025 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c10 : K l28 l27 2049 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c11 : K l30 l29 2049 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c12 : K l33 l31 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c13 : K l35 l34 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c14 : K l37 l36 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c15 : K l39 l38 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c16 : K l43 l40 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c17 : K l45 l44 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c18 : K l47 l46 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c19 : K l49 l48 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c20 : K l52 l50 2097153 := page (size:=364) (bits:=0x21c304f8c5e0a300ba6900ba69828c02e9a900ba9a98c5c18e00b827e9a609fa69802ea9aa418e00b827e855e66a9827e855e9a6a829e67e33ef01b9901b993ef01b9901b99013e317828c02e203a69880e9a900b880e9a9880ea6a60a300b880ea9aa6203aa0a799f8c06e6406e6400b880eaa7e301b9901b9908c5c18e00b880c27e855ea6a6aa4873ef01ba699de6406e99de6699de64fbc06ea6a406ea6a9739909fa157a921c06e99de9a699dea5be66a406eaa6aa858e6400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c21 : K l51 l53 2097153 := page (size:=215) (bits:=0x870c13e317828e660a3998c5c18e827c04e6404e66804e6418e827c04e6404e66804e6413e317828e2030139901399880c04e6404e660a3880c04e6404e6620301399013998c5c18e880c27c04e6404e6427c04e6404e66880c04e9a404e9a418e880c27c04e9a404e9a427c04e9a404e9a6880c04e9a9013a9a9) (by decide +kernel)
theorem c22 : K l51 l50 2097153 := B (p:=4194271) (by decide) c20 c21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c23 : K l42 l54 2097153 := page (size:=105) (bits:=0xe04f8c5e0a399828e66317063a69063a69813e317828c02e6402e660a300b9900b998c5c18e00b9827e6600ba69063802e09f99827e6600ba69) (by decide +kernel)
theorem c24 : K l42 l50 2097153 := B (p:=3596287) (by decide) c22 c23
theorem c25 : K l42 l50 1048577 := W (by decide +kernel) c24
theorem c26 : K l42 l50 524289 := W (by decide +kernel) c25
theorem c27 : K l42 l48 524289 := B (p:=1048447) (by decide) c19 c26
theorem c28 : K l42 l48 262145 := W (by decide +kernel) c27
theorem c29 : K l42 l46 262145 := B (p:=524287) (by decide) c18 c28
theorem c30 : K l42 l44 262145 := B (p:=507901) (by decide) c17 c29
theorem c31 : K l42 l44 131073 := W (by decide +kernel) c30
theorem c32 : K l42 l40 131073 := B (p:=262111) (by decide) c16 c31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c33 : K l56 l55 131073 := page (size:=96) (bits:=0x817c03e4f7a167003832e9851e66a67b00b9900b99003870c32ea6147a690cba9851e9a20399870e802e9a6802e20399880e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c34 : K l59 l57 524289 := page (size:=117) (bits:=0xdc05e859c00e801e66801e6400e1c3801e69801e9a61c3801e00b99802e66007802e6600b99a167003aa0139a4005e027859c00e801e804e69a013a5de66900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c35 : K l63 l60 1048577 := page (size:=465) (bits:=0x2167003832e99ee7e701399601399851ea6a6a67b00b9f9e999f9e9a402ea6a400e1c30cba804e9a6147aaa40cba880c04e84de5f3a69a9a13797cc1ae921dc1c30c06e6406e6430c06e6406e65c1c30c06e6406e6430c06e6406e66921dc1c30c06e6406e6430c06e6406e65c1c30c06e6901b9a430c06e6406e6906ba4870c301b9901b990c301b9901b99a4870c301b9a406e690c301b9a406e9a606ba4870c301b9a406e9a430c06e9a406e9a6921c30c06e9a406e9a430c06e9a406e9a9013a13797ce921c30c06e6406e653b9430c06e6901b9a6921c30c06e653b9901b94ee594ee6430c06e9a406e9a6a4870c301b94ee6653b9901b94ee6653ba6430c06e9a901ba6a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c36 : K l62 l64 1048577 := page (size:=117) (bits:=0x859c00e0cba67b96147a69a99ec02e6402e6400e1c30cba9851e9a432ea6147a20399a20399870e802e3ab998eae66802e2033ab993ab99880ceae993aba69) (by decide +kernel)
theorem c37 : K l62 l60 1048577 := B (p:=2096893) (by decide) c35 c36
theorem c38 : K l62 l60 524289 := W (by decide +kernel) c37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c39 : K l61 l65 524289 := page (size:=190) (bits:=0x2027859c00e0cb801e666801e6400e1c30cb801e6614700799007990cb801e661470079900799870e00799801e66167003832e00799851c01e6401e66801e6400e1c30cb801e6614700799007990cb801e69851c01e69007a69870e007892c02e65802e66007892c02e6402e6600b99) (by decide +kernel)
theorem c40 : K l61 l60 524289 := B (p:=1048573) (by decide) c38 c39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c41 : K l58 l66 524289 := page (size:=108) (bits:=0x5e859c00e0cb99a400e1c30cb990cb99870e66859c00e0cb8c5e59a31799003870c32e317998c5c51e6451e6432e317998c5c51e6451e661c38c5e6631799) (by decide +kernel)
theorem c42 : K l58 l60 524289 := B (p:=1048447) (by decide) c40 c41
theorem c43 : K l58 l57 524289 := B (p:=602143) (by decide) c34 c42
theorem c44 : K l58 l57 262145 := W (by decide +kernel) c43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c45 : K l41 l67 262145 := page (size:=137) (bits:=0x93dc0de859c00e6400e66027859c00e6400e61c399859c00e0cb969003870c32e50cb99870e640de859c00e69003870e661c399809e167003a69003870e661c399859c00e9a9003870e9a61c3a69) (by decide +kernel)
theorem c46 : K l41 l57 262145 := B (p:=524287) (by decide) c44 c45
theorem c47 : K l41 l57 131073 := W (by decide +kernel) c46
theorem c48 : K l41 l55 131073 := B (p:=262111) (by decide) c33 c47
theorem c49 : K l41 l40 131073 := B (p:=253951) (by decide) c32 c48
theorem c50 : K l41 l40 65537 := W (by decide +kernel) c49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c51 : K l70 l68 131073 := page (size:=338) (bits:=0x83dc17c03ea16799805e859e04f99870c13e6413e66859e04f9818e661c304fa60639904fa60639900fa859e04f99870c13e6413e66017a167813e007828e660a399818c01e9a401e9a61c304f801e0a399828e66063007a09f99a09f99007a9a904f801e0a3880e6620399828e20399880e66063007a20309f9909f99a20309fa6909fa69007a203a69a203a69017c03ea167a61c399805e859e801e9a61c3801e9a9801e880e66880e6400fa859ea61c3a9a880e64) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c52 : K l69 l71 131073 := page (size:=149) (bits:=0x20f700f80de9809e66037017a16799a16799017809e16799859e66027859e661679900f80de9809e16799859e66037017a16799a1679870e6405e027859e61c399859e9870e66027859e9870e66167a61c399) (by decide +kernel)
theorem c53 : K l69 l68 131073 := B (p:=262111) (by decide) c51 c52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c54 : K l32 l72 131073 := page (size:=156) (bits:=0x3f803e4f70379809e640de664f7037017a69017809e6602799037017a69017809e6602799817c03e4f7a6993dc05e859e66859e6405e859e66859e6403e4f7a6993dc05e859e66859e6405e859e61c399a167a61c399) (by decide +kernel)
theorem c55 : K l32 l68 131073 := B (p:=253951) (by decide) c53 c54
theorem c56 : K l32 l68 65537 := W (by decide +kernel) c55
theorem c57 : K l32 l40 65537 := B (p:=131071) (by decide) c50 c56
theorem c58 : K l32 l40 32769 := W (by decide +kernel) c57
theorem c59 : K l32 l38 32769 := B (p:=63487) (by decide) c15 c58
theorem c60 : K l32 l36 32769 := B (p:=37633) (by decide) c14 c59
theorem c61 : K l32 l36 16385 := W (by decide +kernel) c60
theorem c62 : K l32 l34 16385 := B (p:=19423) (by decide) c13 c61
theorem c63 : K l32 l34 8193 := W (by decide +kernel) c62
theorem c64 : K l32 l31 8193 := B (p:=16381) (by decide) c12 c63
theorem c65 : K l32 l31 4097 := W (by decide +kernel) c64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c66 : K l21 l73 4097 := page (size:=56) (bits:=0xa193a1ac3ce02399808e660239983ce0239922c2fe642fe66023922e6648b99) (by decide +kernel)
theorem c67 : K l21 l31 4097 := B (p:=8191) (by decide) c65 c66
theorem c68 : K l21 l31 2049 := W (by decide +kernel) c67
theorem c69 : K l21 l29 2049 := B (p:=3967) (by decide) c11 c68
theorem c70 : K l21 l27 2049 := B (p:=3511) (by decide) c10 c69
theorem c71 : K l21 l27 1025 := W (by decide +kernel) c70
theorem c72 : K l21 l25 1025 := B (p:=1213) (by decide) c9 c71
theorem c73 : K l21 l25 513 := W (by decide +kernel) c72
theorem c74 : K l21 l23 513 := B (p:=991) (by decide) c8 c73
theorem c75 : K l21 l19 513 := B (p:=877) (by decide) c7 c74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c76 : K l20 l74 513 := page (size:=299) (bits:=0x70319fa7df1bf812e6627f04b9811e6412e6047991bf812e60479989fc12e60479904ba604799a7df89ec12e9811e9a412e9811e9a627b04ba5f799811e5f79c3e59c3e665f79c3e6670f9904ba5f799811e5f7a6997de808e66808e6467e86f86fe04ba6047a6989fc12ea6047a9a904ba923e66047a48f808e6602399a48f808e70b999c2e660239c2e6670b9986fe04ba83ce97b02382fe660bf99023a69808e9a40) (by decide +kernel)
theorem c77 : K l20 l19 513 := B (p:=607) (by decide) c75 c76
theorem c78 : K l20 l19 257 := W (by decide +kernel) c77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c79 : K l77 l75 513 := page (size:=98) (bits:=0x25ef587a97f04ba6047864e661939904ba1ce19399864d7ee657ee66873047864e661939a60e6411e1935fb9a57ee9a61935fba695fba690) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c80 : K l80 l78 1025 := page (size:=393) (bits:=0x6ad4fe8c2d63c9ec12e9fcc61e6660479fcc61e6999fcc61e9a6904ba18799811e187a69861e9a49ec12ea6047a71b99a71b9904ba9811e9c6e68770239902399a71b808e668770239a408e698f9927b04ba9811ea6a0239904baa6047a808e66a023a69962e27b04b8ebea023a00f9fae2f7999c4cbde64bde667eb0178bde662f79a405e7132f79a4bde9a67132f7a692f7a69a00f9fae2f7a62c00ea6a400ea6a6003aa6a00b999c4cbde003aa61e013a7efa69a7ef81ae67179981ae9a6013a7efa717806ea6a601baa6aa400000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c81 : K l84 l81 4097 := page (size:=216) (bits:=0x9ec12e864e447808e97fc03e6403e6697fc03e9805e6403e601799808e97fc03e8d5cbde64bde660178d5cbde692f79a63572f7a692f7a6900fa2f799805e2f7a698bde9a697fc03e8d5cbde003a9a9fdc02e6402e66003a9fde66a7f700b9c7e6671f9a402e71f999c7e692f7800ea9a802e9a9000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c82 : K l83 l85 4097 := page (size:=355) (bits:=0x9ec12e864e9a3f3023996047864e8fcc08e03f9980fe6408e603f99a3f3023922c0fe605f00f9900f9903f803e6605f00f9900f99922c0fe00f99817c03e6403e640fe00f99817c03e6403e601799023922c0fe605f00f9900f9903f803e6605f00f9900f99922c0fe00f99817c03e6403e640fe00f980dc05e6405e6605f00f9805e6403e9805e66193a3f3023a5ff00f9900f99a5ff00f9900f99023a00f99a00f9805e6404ba193a3f30239a408e69a3f3023922e600f99922e00f99803e6408e48b9803e6648b803e6600f9805e64) (by decide +kernel)
theorem c83 : K l83 l81 4097 := B (p:=5113) (by decide) c81 c82
theorem c84 : K l83 l81 2049 := W (by decide +kernel) c83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c85 : K l82 l86 2049 := page (size:=66) (bits:=0x89ec12e864e66047864e6619398b9e6412e864e66047864e2e7998b9e661938b9e662e799) (by decide +kernel)
theorem c86 : K l82 l81 2049 := B (p:=2557) (by decide) c84 c85
theorem c87 : K l82 l81 1025 := W (by decide +kernel) c86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c88 : K l79 l87 1025 := page (size:=193) (bits:=0x53fa30b58f27b04ba60479904ba60479927b04b9811e6412e9811e649ec12e9811e6412e9811e6658b89ec12e3af998ebc11e19399864e6411e19399864e6412e3af998ebc11e19399864e6411e19399864e6627b04ba19399811e19399864e9a412e864e66047864e9a6193a69) (by decide +kernel)
theorem c89 : K l79 l81 1025 := B (p:=1279) (by decide) c87 c88
theorem c90 : K l79 l78 1025 := B (p:=1213) (by decide) c80 c89
theorem c91 : K l79 l78 513 := W (by decide +kernel) c90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c92 : K l93 l88 4097 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c93 : K l95 l94 4097 := page (size:=165) (bits:=0x12ea48f8fcc08ea1ec03e6403e66a1ec03e624f017990179900f9805e6408e803e66803e24f99893c05e6405e663f3023a00fa601799a00fa9805e9a408e803e9805e9a6803ea003a69805e800e801e69a007802e6600b990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c94 : K l92 l96 4097 := page (size:=379) (bits:=0x12ea8fcc65c08e6408e6465c08e6408e66047a8fcc65c08e03f803e6605f00f9900f9980fe00f980dc05e6405e6605f00fa60179900fa60179902380fe00f980dc05e6405e6605f00f9805e6403e9805e6603f803e0379980dc05e6405e6605f00fa60179a403e9805e9a465c08e03f803e6605f00f9805e6403e60179980fe00f80de660370179901799817c03e9805e6403e9805e03b9980ee6408e03f803e0379980dc05e6405e6605f00fa60179900fa60179980fe00f80de66037017a69017809e6602799817c03ea6017a6900fa9805e800e66800e64) (by decide +kernel)
theorem c95 : K l92 l94 4097 := B (p:=7933) (by decide) c93 c94
theorem c96 : K l92 l88 4097 := B (p:=5113) (by decide) c92 c95
theorem c97 : K l92 l88 2049 := W (by decide +kernel) c96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c98 : K l102 l97 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c99 : K l105 l103 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c100 : K l107 l106 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c101 : K l109 l108 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c102 : K l112 l110 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c103 : K l114 l113 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c104 : K l116 l115 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c105 : K l118 l117 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c106 : K l120 l119 2097153 := page (size:=476) (bits:=0x25437237279cac57c01e24b05700b912e54754b9669912e54754b999a402e44b951d52e6669912e54754b999a415c02ea6a402ea6a605700b912e54754b999a644b951d52e666900b912e54754b999a644b951d52e603137999a69a9007802ea6a600baa6a915f007892c15c02ea6a402ea6a60313799905700ba9aa402ea9aa605700ba980c4de666a6031379a6402ea6031379a66a603137a6829e669007802ea9aa600baa9aa829e01ba3c7a69a3c7a87f99a9806e8f1ea1fe9a9aaa65e64801e05700baa6aa402eaa6aa0a799815c02eaa90801e05700baa9aa9c5c29e6429e601b9900baa9c5e642007815c02e68baa9939900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c107 : K l111 l121 2097153 := page (size:=358) (bits:=0x950dc8dc9c32e72b15f007892c15e44b01399644b0139901399057804e6601399815e44b0139901399912c04e6404e6401e804e66804e6457c01e24b057804e6601399057804e6601399815e01399804e6401e804e66804e6672b147007815e9a6057a69007815e9a6057a9a9147007815e9a6057a9a9007815ea6a6057a9a9801e057804e6601399815e01399804e69801e057804e6601399815e013a69804e9a6007815e68b01399013a699a2c04e9a404e9a60579a2c04e9a404e9a668b013a69013a69) (by decide +kernel)
theorem c108 : K l111 l119 2097153 := B (p:=4194271) (by decide) c106 c107
theorem c109 : K l111 l119 1048577 := W (by decide +kernel) c108
theorem c110 : K l111 l117 1048577 := B (p:=1799731) (by decide) c105 c109
theorem c111 : K l111 l115 1048577 := B (p:=1654531) (by decide) c104 c110
theorem c112 : K l111 l115 524289 := W (by decide +kernel) c111
theorem c113 : K l111 l113 524289 := B (p:=1048573) (by decide) c103 c112
theorem c114 : K l111 l110 524289 := B (p:=720763) (by decide) c102 c113
theorem c115 : K l111 l110 262145 := W (by decide +kernel) c114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c116 : K l104 l122 262145 := page (size:=97) (bits:=0x22b39a1cd5e003950dc8dc9c32e666665437237279999800e5430cb999950e15f969800e9a6800e5430cba614799a6543a00b99a00b99) (by decide +kernel)
theorem c117 : K l104 l110 262145 := B (p:=524287) (by decide) c115 c116
theorem c118 : K l104 l108 262145 := B (p:=349183) (by decide) c101 c117
theorem c119 : K l104 l106 262145 := B (p:=300823) (by decide) c100 c118
theorem c120 : K l104 l106 131073 := W (by decide +kernel) c119
theorem c121 : K l104 l103 131073 := B (p:=253951) (by decide) c99 c120
theorem c122 : K l104 l103 65537 := W (by decide +kernel) c121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c123 : K l101 l123 65537 := page (size:=253) (bits:=0x82fe67f68300f8ace687357999a62b30179a1cd5e666687357a699017a6a403ea6017a9a900f8ace35799a62b30178d5e60799981e66357981e666079a405e981e66981e9a60f700f8ace357a69a98acc05e357a698d5e813e66813e6405ea04f99a813e6403e2b38d5e9a6a98acc05e357a9a801e66357a9cae66a815e6405ea801e9a4) (by decide +kernel)
theorem c124 : K l101 l103 65537 := B (p:=131071) (by decide) c122 c123
theorem c125 : K l101 l103 32769 := W (by decide +kernel) c124
theorem c126 : K l101 l97 32769 := B (p:=63487) (by decide) c98 c125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c127 : K l100 l124 32769 := page (size:=202) (bits:=0x3ce02382fe67f68300f9900f9900f9983dc03e62b301799403e62b3017990179982fe67f68300f8ace662b3017990179900fa60179900f8ace662b3017990179983dc03e2b3998acc05e6405e6403e2b3998acc05e6405e66023a00f8ace662b30179901799a00f8ace9a62b3017a6800e6405e9a00399) (by decide +kernel)
theorem c128 : K l100 l97 32769 := B (p:=40903) (by decide) c126 c127
theorem c129 : K l100 l97 16385 := W (by decide +kernel) c128
theorem c130 : K l100 l97 8193 := W (by decide +kernel) c129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c131 : K l99 l125 8193 := page (size:=155) (bits:=0xa4470f3808e0bf03f9903f9982fc0fe640fe6602380fe6603f990f3808e0bf03f9903f9982fc0fe667f68305f00f9900f99503f83dc03e6403e660f705f00f9900f9905f00f9900f99808e03f9817c03e6403e6603f803e6605f00f9900f99) (by decide +kernel)
theorem c132 : K l99 l97 8193 := B (p:=16381) (by decide) c130 c131
theorem c133 : K l99 l97 4097 := W (by decide +kernel) c132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c134 : K l98 l126 4097 := page (size:=18) (bits:=0xa911c3ce643ce602399) (by decide +kernel)
theorem c135 : K l98 l97 4097 := B (p:=8191) (by decide) c133 c134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c136 : K l91 l127 4097 := page (size:=21) (bits:=0x12ea6047a0f399a0f399) (by decide +kernel)
theorem c137 : K l91 l97 4097 := B (p:=5113) (by decide) c135 c136
theorem c138 : K l91 l97 2049 := W (by decide +kernel) c137
theorem c139 : K l91 l88 2049 := B (p:=3967) (by decide) c97 c138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c140 : K l90 l128 2049 := page (size:=76) (bits:=0x1bf812e9811e9a627f04ba9811e9a2e79904ba9811e8b9d23e6523e668b9d23e6523e660b0239902399) (by decide +kernel)
theorem c141 : K l90 l88 2049 := B (p:=2557) (by decide) c139 c140
theorem c142 : K l90 l88 1025 := W (by decide +kernel) c141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c143 : K l89 l129 1025 := page (size:=245) (bits:=0x53f86fe30b58f04b9811e6412e60479904ba6047998c2d63c9fc12e9811e6412e9811e649fc12e9811e6412e9811e649fc12e9811e6412e9811e69962c6fe04b8ebe663af047990479989fc12e3af998ebc11e9a411e9a412e3af9a63af047a69047a691bf812e9811e9a627f04ba9811ea6a412ea6047a48f99a48f9cbc08e6408e6672f0239902399) (by decide +kernel)
theorem c144 : K l89 l88 1025 := B (p:=1279) (by decide) c142 c143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c145 : K l76 l130 1025 := page (size:=255) (bits:=0x6ad4fe1bf8c2d63c12e6412e6412e6630b58f27f04b9904b9927f04b9904b9927f04b9904b99962c6fe04b9989fc12e6412e63af04799047991bf812e60479989fc12e60479904ba604799881c6fe04b9811e6627f04ba60479904ba6047991bf8a4c12e9811e6412e9811e6629327f04ba60479864e6412e9811e19399864e649fc12e9811e19399864e6412e864e66047864e6619399) (by decide +kernel)
theorem c146 : K l76 l88 1025 := B (p:=1213) (by decide) c144 c145
theorem c147 : K l76 l88 513 := W (by decide +kernel) c146
theorem c148 : K l76 l78 513 := B (p:=991) (by decide) c91 c147
theorem c149 : K l76 l75 513 := B (p:=619) (by decide) c79 c148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c150 : K l5 l131 513 := page (size:=294) (bits:=0x49319f86ad4fe8834fb1bf991bf991bf99962c6fe646fe662074fb1bf991bf994fb1bf8a4c12e6412e6629327f04b9904b9927f04b9904b991bf98a4c9fc12e6412e649fc12e6412e661ab53fa20d3ee66658b989ec12e6412e662074fb89ec12e6412e6627b04b9904b994fb8a4c9ec12e6412e60479927b04b9811e6412e6047998a4c9ec12e60479904b9811e649ec12e60479904b9811e6658793ee667fb4fb812e6604b9811e653ee04b9811e6604ba604799) (by decide +kernel)
theorem c151 : K l5 l75 513 := B (p:=607) (by decide) c149 c150
theorem c152 : K l5 l75 257 := W (by decide +kernel) c151
theorem c153 : K l5 l19 257 := B (p:=439) (by decide) c78 c152
theorem c154 : K l5 l17 257 := B (p:=379) (by decide) c6 c153
theorem c155 : K l5 l17 129 := W (by decide +kernel) c154
theorem c156 : K l5 l15 129 := B (p:=151) (by decide) c5 c155
theorem c157 : K l5 l15 65 := W (by decide +kernel) c156
theorem c158 : K l5 l13 65 := B (p:=127) (by decide) c4 c157
theorem c159 : K l5 l11 65 := B (p:=109) (by decide) c3 c158
theorem c160 : K l5 l11 33 := W (by decide +kernel) c159
theorem c161 : K l5 l9 33 := B (p:=61) (by decide) c2 c160
theorem c162 : K l5 l7 33 := B (p:=43) (by decide) c1 c161
theorem c163 : K l5 l1 33 := B (p:=37) (by decide) c0 c162
theorem c164 : K l5 l1 17 := W (by decide +kernel) c163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c165 : K l134 l132 33 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c166 : K l136 l135 65 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c167 : K l138 l137 65 := page (size:=47) (bits:=0x40eaa812ea99b808ea67c03ea9805ea9aa900faa400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c168 : K l141 l139 257 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c169 : K l143 l142 513 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c170 : K l145 l144 1025 := page (size:=200) (bits:=0x733881e04b905e9925e66417047a68f2e7992e799a68f2e7992e799047925e2e7998b9e664978b9e662e7808e6660b02399023998a4c12e417a68f8fcc08e6408e669a33f30239a408e64fcc08e690239a6497a3f3023a00fa60179a6803ea6017a00399a00399023a00fa9805ea6a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c171 : K l140 l146 1025 := page (size:=424) (bits:=0x1ccd4fe3cf8c2d63c12e4173d34ff9999905cf4d3fc11e6411e6411e6411e6412e41796417047990479904b905e6641704799047999cdc12e9811e6904ba6047a69962e04b905cebe64ebe664173af047a69047a693af047925e6649799047925e6649799812e417a649799905c11e9a3e669a3e6411e497a69925e9cbc08e6408e669cbc08e688b990239a22e663cf8878c2c12e3d3998f4c11e18799861e6411e9a412ea6047a9a98c2c12e3d3861e6698f4c11e1878e1e669861e38799a02399047a808e66a0239a412ea9811ea02380fe6603f803e6605f00f9900f99221e73704ba9811ea6a0239904baa023990) (by decide +kernel)
theorem c172 : K l140 l144 1025 := B (p:=1279) (by decide) c170 c171
theorem c173 : K l140 l144 513 := W (by decide +kernel) c172
theorem c174 : K l140 l142 513 := B (p:=739) (by decide) c169 c173
theorem c175 : K l140 l142 257 := W (by decide +kernel) c174
theorem c176 : K l140 l139 257 := B (p:=439) (by decide) c168 c175
theorem c177 : K l140 l139 129 := W (by decide +kernel) c176
theorem c178 : K l140 l139 65 := W (by decide +kernel) c177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c179 : K l133 l147 65 := page (size:=32) (bits:=0xa4bf8f2e1ab73353f9573399a6703a686f99) (by decide +kernel)
theorem c180 : K l133 l139 65 := B (p:=127) (by decide) c178 c179
theorem c181 : K l133 l137 65 := B (p:=109) (by decide) c167 c180
theorem c182 : K l133 l135 65 := B (p:=73) (by decide) c166 c181
theorem c183 : K l133 l135 33 := W (by decide +kernel) c182
theorem c184 : K l133 l132 33 := B (p:=43) (by decide) c165 c183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c185 : K l4 l148 33 := page (size:=381) (bits:=0x67397ac40e277910d2fe564bf9989de4434bf99992fe99c0e6440e277a6989de904e66a610389de443904d26e6526e664f399a49b86ae66989de443904d26e1ab8f3e6620799a949b97bc6ae3cf99881e3b704b9904b998a4cedc12e6412e64edc12e6412e6047991ab8f3e30b3b704b9904b993b704b9904b999cdcedc12e6412e64edc12e6412e662078edc12e60479904b9811e662933b704ba60479904ba6047993b704ba60479904ba6047a6997bea23c12e6412e66a23c12e60479904ba60479993cea3b704b9904b99a8edc12e9811e6412e9811e7db999f6e64) (by decide +kernel)
theorem c186 : K l4 l132 33 := B (p:=37) (by decide) c184 c185
theorem c187 : K l4 l132 17 := W (by decide +kernel) c186
theorem c188 : K l4 l1 17 := B (p:=31) (by decide) c164 c187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c189 : K l156 l149 257 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c190 : K l159 l157 4097 := page (size:=49) (bits:=0x12e597217a808e20b803e6600f99882e00fa601799803e9805e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c191 : K l163 l160 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c192 : K l165 l164 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c193 : K l168 l166 131073 := page (size:=219) (bits:=0x3f803e16b037a003a69809e003a38b968e2e66003a38b99a38b99037a003a9a9809e003a983e601399a983c02e913e66913e6402e913e66913e69216b037017a003a38b0078c6c10e6410e6631b04399043990078f6e663db99a38b0078c6c02e6402e6631b00b9900b990078f6c02e6402e663db00b9900ba6900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c194 : K l171 l169 262145 := page (size:=119) (bits:=0xf85ae84ec00e32f9a4ce2e66698cbe69338b8c6c02e6402e663db00b9900b99802e668c6c02e6402e6400e8e2e31b04399043963db99a38b8c6c02e6402e663db00b9900b990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c195 : K l174 l172 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c196 : K l176 l175 524289 := page (size:=266) (bits:=0x284ec00e32f9a4ce2e31b043804e73b984d06e65984d06e659cee61341b9941b99984d06e6506e669cee41b99906e6410e013a41b99a41b81ae6674306b9906b99a906e99d0e663db804e906e99d0e66906e06ba24e66893999d0c1ae9a41ae9a4810e013a613a69a61381ae9a606ba69aaa0c301b9a406e69a31b804e73baa0c301b9cfe6673fa6901b9cfe999cfe9a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c197 : K l173 l177 524289 := page (size:=244) (bits:=0xa13b0038cbe69338b00798c6c10e5401e63db990079810e5801e631b9632f9a4ce2c01e31b00b9900b998c6c02e6402e6401e3db00b9900b998f6c02e6402e6401e00b99802e660078c6c02e6402e6631b00b9900b99003a38b0078c6c10e6410e6631b04399043990078f6e663db99a38b0078c6c02e6402e6631b00ba6900b9a401e3db00b9a402e9a63db00ba6900ba69) (by decide +kernel)
theorem c198 : K l173 l175 524289 := B (p:=1048573) (by decide) c196 c197
theorem c199 : K l173 l172 524289 := B (p:=699007) (by decide) c195 c198
theorem c200 : K l173 l172 262145 := W (by decide +kernel) c199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c201 : K l170 l178 262145 := page (size:=46) (bits:=0x216ba13b0038cbe6632f99003a69a13b003a9a9003a9a9) (by decide +kernel)
theorem c202 : K l170 l172 262145 := B (p:=524287) (by decide) c200 c201
theorem c203 : K l170 l169 262145 := B (p:=524221) (by decide) c194 c202
theorem c204 : K l170 l169 131073 := W (by decide +kernel) c203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c205 : K l167 l179 131073 := page (size:=367) (bits:=0x200f85ac0de84ec00e6400e6602784ec00e6400e6613b0039900399037a13b0039900399809e13b003990039984ec00e6400e6616b037017a13b0039900399a13b0038cbe58cbe6400e9a405e02784ec00e32f9632f99003a6984ec00e32f998cbe6400e9a602784ec00e32f998cbe6400e9a613b0038cbe6632f99003a68e2e5037017a13b003a69003a69a13b003a69003a69017809e13b003a69003a6984ec00e9a00799003a00799a00799809e13b003a9a9003a9a984ec00ea6a60f00b9900b99003a983e66a60f00b9900b99) (by decide +kernel)
theorem c206 : K l167 l169 131073 := B (p:=262111) (by decide) c204 c205
theorem c207 : K l167 l166 131073 := B (p:=249727) (by decide) c193 c206
theorem c208 : K l167 l166 65537 := W (by decide +kernel) c207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c209 : K l162 l180 65537 := page (size:=297) (bits:=0x882c0fe00f85ac0de640de6616b037017a69017809e6602799037017a69017809e6602799817c03e16ba6985ac05e9a405e9a13b9900f85ae9a616b017a13b99a13b99017a13b99a13b9903f803e16b037a602799037a60279985ac0dc05e9a9017809e9a6027a69037017a6a405e027a69809e9a605f00f85aea6a616b017a9aa405ea9aa403e16ba9a985ac05ea9aa38b9405ea801e66aa60fa69) (by decide +kernel)
theorem c210 : K l162 l166 65537 := B (p:=131071) (by decide) c208 c209
theorem c211 : K l162 l166 32769 := W (by decide +kernel) c210
theorem c212 : K l162 l166 16385 := W (by decide +kernel) c211
theorem c213 : K l162 l166 8193 := W (by decide +kernel) c212
theorem c214 : K l162 l164 8193 := B (p:=16381) (by decide) c192 c213
theorem c215 : K l162 l160 8193 := B (p:=15607) (by decide) c191 c214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c216 : K l182 l181 8193 := page (size:=376) (bits:=0x47a697808e03f8bec03e616b0370179901799037017990179900f985ac0dc05e6405e640dc05e6405e662fb05f00f85ae585ac05e6405e6403e16b9985ac05e6405e6417c03e16b9985ac05e6405e6403e16b9985ac05e6405e6603f8bec03e16b037990379985ac0dc05e6405e640dc05e6405e6403e16b037990379985ac0dc05e64539405e45302799645302799027990370179a405e02799809e662fb05f00f85ae6616b017914e6645399017a6900f85ae6616b017914e6645399017a6905f00f85ae6616b017914e6645399017a6900f85ae45399a616b017914e6645399017a690) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c217 : K l161 l183 8193 := page (size:=340) (bits:=0x11e9a5e023882c0fe640fe6620b03f9903f999ffc08e20b03f9903f99882c0fe674705f00f9900f9905f00f9900f9903f9d1c03e6403e6674705f00f9900f9905f00f9900f99023882c0fe605f00f9900f9903f803e6605f00f9900f99882c0fe00f99817c03e6403e640fe00f99817c03e6403e601799a697808e20b803e616b01799600f985ac05e6405e6620b803e16b9985ac05e6405e6600f85ae6616b01799017999ffc08e20b9d1c03ea13b8cbe5a6017a13b8cbe00799801e66801e8970579905799a25c15e6415e6400) (by decide +kernel)
theorem c218 : K l161 l181 8193 := B (p:=15607) (by decide) c216 c217
theorem c219 : K l161 l160 8193 := B (p:=12703) (by decide) c215 c218
theorem c220 : K l161 l160 4097 := W (by decide +kernel) c219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c221 : K l158 l184 4097 := page (size:=50) (bits:=0x2597217a69799a697808e667ff0239902399217a808e66a023a69) (by decide +kernel)
theorem c222 : K l158 l160 4097 := B (p:=8191) (by decide) c220 c221
theorem c223 : K l158 l157 4097 := B (p:=5503) (by decide) c190 c222
theorem c224 : K l158 l157 2049 := W (by decide +kernel) c223
theorem c225 : K l158 l157 1025 := W (by decide +kernel) c224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c226 : K l155 l185 1025 := page (size:=165) (bits:=0xa3b704b965d53e617233996553e617233999a659754f047985c8ce666617233999047a6954f047985c8ce666617233999047a6904b965d53e23399a553e23399a659754f04788ce9a6233a69047a9a954f04788ce9a6233a69047a9a9) (by decide +kernel)
theorem c227 : K l155 l157 1025 := B (p:=1951) (by decide) c225 c226
theorem c228 : K l155 l157 513 := W (by decide +kernel) c227
theorem c229 : K l155 l157 257 := W (by decide +kernel) c228
theorem c230 : K l155 l149 257 := B (p:=487) (by decide) c189 c229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c231 : K l154 l186 257 := page (size:=134) (bits:=0x3ae884e9a3b774b04b9904b9974b04b9904b99aa3b774b04b844e66113047990479904b844e661130479a411e9a5d2c12e11399844c11e680399047a00e668039904b844e66113047a69047a69) (by decide +kernel)
theorem c232 : K l154 l149 257 := B (p:=397) (by decide) c230 c231
theorem c233 : K l154 l149 129 := W (by decide +kernel) c232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c234 : K l153 l187 129 := page (size:=68) (bits:=0x83ae49b86ac84e6484e661ab213992139881e6649b86ae3cf998f3c81e6481e661ab8f3e6620799) (by decide +kernel)
theorem c235 : K l153 l149 129 := B (p:=199) (by decide) c233 c234
theorem c236 : K l153 l149 65 := W (by decide +kernel) c235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c237 : K l152 l188 65 := page (size:=38) (bits:=0x8f5e0eb926e6649b99964c3ae9a90eba21399a9) (by decide +kernel)
theorem c238 : K l152 l149 65 := B (p:=127) (by decide) c236 c237
theorem c239 : K l152 l149 33 := W (by decide +kernel) c238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c240 : K l151 l189 33 := page (size:=47) (bits:=0x21038f5e9964e663d7a49349b19f9919f9949b96593867e6619f99) (by decide +kernel)
theorem c241 : K l151 l149 33 := B (p:=61) (by decide) c239 c240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c242 : K l150 l190 33 := page (size:=105) (bits:=0x35397ac40e3d7998f5e4bf99964e6440e9a997ac40e3d792fc3ae643ae665930eb990eb998f5e4bf0eb990eb99964c3ae643ae69103a0eb99a0eba69) (by decide +kernel)
theorem c243 : K l150 l149 33 := B (p:=43) (by decide) c241 c242
theorem c244 : K l150 l149 17 := W (by decide +kernel) c243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c245 : K l3 l191 17 := page (size:=33) (bits:=0x267397ac40e63d7991039a61038f5e663d799) (by decide +kernel)
theorem c246 : K l3 l149 17 := B (p:=31) (by decide) c244 c245
theorem c247 : K l3 l1 17 := B (p:=19) (by decide) c188 c246
theorem c248 : K l3 l1 9 := W (by decide +kernel) c247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c249 : K l198 l192 65 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c250 : K l200 l199 65 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c251 : K l202 l201 129 := page (size:=238) (bits:=0x24570eba61b213a55304b9811e6412e604799a04b885e662170479d3e6674f990479d3e6674f99213a55304ba604788ce662339904ba9811e9a9a04b885ea6a0239a6217047a808e20b03f803e6605f00f9900f9903f803e6605f00f9900f99882c0fe00f99817c03e60179900f9805e640fe00f980dc05e6405e6605f00fa60179900fa60179900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c252 : K l205 l203 257 := page (size:=391) (bits:=0x8d6cf2e1aba30b04ba28cccd3fc44e6444e653fc44e18799861e6444e645b9933399a28cccd3fc44c11e18799861e6411e18799861e6444c11e45b99916e6411e45b99916e653fc44c11e18799861e6411e18799861e69113047916e6645b99047916e6645b9a69e64ccc11e753999d4e6411e753999d4e6412e333113a69113a698ccc44c11e9a411ea6a444c11ea01e5a80799047a9a9881e04b8ccc44ea01cb9e89f023a4c300f9805e6403e601799a4c300fa60179a403e9805e9a408e803e9805e66803ea6017a0d30039900399a0d30039900399982e27c08e803eaaa400000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c253 : K l209 l206 1025 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c254 : K l212 l210 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c255 : K l214 l213 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c256 : K l216 l215 65537 := page (size:=442) (bits:=0x203f987d66c03e0378fee58fec09e6409e660370178fee663fb990178fec09e6409e663fb027990279900f80de9809e66037017a6800e6405e027800e6600399809e00399800e6403e037a60279980dc05e9a405e0279931c00e6400e66027931c00e6400e664c70039900399987d66c17c03e8fee660178fee00399800e663fb800e660039900fa3fb99805e3fb800e66003998fee0039a6ac99e65800e9a417c03ea00399805e800e66800e9a403ea00399805e800e9a6800ea6a417c03ea6017a4c70039900399a4c7003a69003a6900fa931c00e6400e66017a4c7003a69003a6801e66931c00ea6a400ea75799a9d5c02e6402e69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c257 : K l211 l217 65537 := page (size:=142) (bits:=0x203f987d66c03e0379980dc05e6405e6403e0379980dc05e6405e6403e0379980dc05e6405e6661f59b05f00fa60179900fa60178fee58fee6417c03e9805e9a403e9805e9a417c03e9805e6900fa6017a69) (by decide +kernel)
theorem c258 : K l211 l215 65537 := B (p:=131071) (by decide) c256 c257
theorem c259 : K l211 l215 32769 := W (by decide +kernel) c258
theorem c260 : K l211 l215 16385 := W (by decide +kernel) c259
theorem c261 : K l211 l213 16385 := B (p:=31231) (by decide) c255 c260
theorem c262 : K l211 l213 8193 := W (by decide +kernel) c261
theorem c263 : K l211 l210 8193 := B (p:=16381) (by decide) c254 c262
theorem c264 : K l211 l210 4097 := W (by decide +kernel) c263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c265 : K l208 l218 4097 := page (size:=17) (bits:=0xa233a02399a02399) (by decide +kernel)
theorem c266 : K l208 l210 4097 := B (p:=8191) (by decide) c264 c265
theorem c267 : K l208 l210 2049 := W (by decide +kernel) c266
theorem c268 : K l208 l210 1025 := W (by decide +kernel) c267
theorem c269 : K l208 l206 1025 := B (p:=1951) (by decide) c253 c268
theorem c270 : K l208 l206 513 := W (by decide +kernel) c269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c271 : K l222 l219 2049 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c272 : K l226 l223 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c273 : K l228 l227 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c274 : K l231 l229 131073 := page (size:=349) (bits:=0x3f8bec03e037a0d3003a69003a6a6027834c00e83fe6683fe614b00b9900b99003aa6a00b99834c00e83fe9852e6683fe00ba69852c02e9a402e9a400ea804e66a00ba13faa80b01ba6901ba6a42037017a0d3003a0ff007967e013a69804ea6a659f804ea6a6013aa6a06ba69007852e013aa6a06b99804eaa80b38f01ba6901ba6938f01ba6a406e9a900000f80de834c00e83fe59f82ec04ea6a06b99013a9d6e66a06ba6982ec04eaa80b01ba6901ba690000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c275 : K l234 l232 262145 := page (size:=22) (bits:=0xbec17c03ea003aa013a6900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c276 : K l236 l235 262145 := page (size:=346) (bits:=0x17c03e17ba0d30e7003879e0ff8ade662b714b9914b99a9879e0ff8adc02e6402e662b714b00b9900b82ee660bb9914b00b9900b82ee660bb99a00b982ee6400e83fe9852e60bb0139901399a0ff802e0bb9982ee6614b00b82ee660bb850e661439900b82ee14399850e660bb850e66143990e7003a8ade0bb013990139982ec04e6404e66a2b700b82ee13f9984fe660bb84fe6613f9900b82ee13f9984fe660bb84fe6613f99003aa0bb01384fc50e6450e6613f143991439901384fc50e6450e6613f143991439900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c277 : K l238 l237 262145 := page (size:=205) (bits:=0x3e17ba0d30e7003879e0ffa614b99a9879e0ff802e6614b00b9900b99a00b99003a0ffa614b99a0ff802e9a614b00ba6900ba690e7003aa6a00ba69003aa01399a802e84fc50ea6a9143aa6a806e6684fc50ea0a7988c06e9a901ba9a9988c06ea6a406ea6a900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c278 : K l240 l239 262145 := page (size:=452) (bits:=0x217b017a0d30e7003879e0ff0078ade662b7990078adc52e6452e662b714b9914b99801e9a61e783fc01e2b700b9900b998adc02e6402e6401e2b714b00b9900b9a452c02e6402e662b714b00b9a402e9a452c02e6900ba69801e00b99802e69003a0ff007a69007852e6614b9804e6683fc01e00ba69802e9a401e14b00ba6900ba69852c02e9a1439900ba14399a143990e7003a0078ade662b7804e6601399a0078adc02e9a402e9a62b700ba13f99a13f9900ba13f99a13f99003a007a01399a01384fc50e6450e6613f1439914399a007802e84fc50ea6a9143aa6a806e6684fc50ea0a7988c06ea6a406ea6a662301ba9a901ba9aa400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c279 : K l233 l241 262145 := page (size:=86) (bits:=0x85ee834c39c00e1e799879e6400e9a439c00e9a400e9a6834c00e107983fe6610783fe660ff99003841e9a6107a69) (by decide +kernel)
theorem c280 : K l233 l239 262145 := B (p:=524287) (by decide) c278 c279
theorem c281 : K l233 l237 262145 := B (p:=524221) (by decide) c277 c280
theorem c282 : K l233 l235 262145 := B (p:=499423) (by decide) c276 c281
theorem c283 : K l233 l232 262145 := B (p:=378583) (by decide) c275 c282
theorem c284 : K l233 l232 131073 := W (by decide +kernel) c283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c285 : K l243 l242 262145 := page (size:=271) (bits:=0xbec03e037a00399809e003a69800e9a6037017a003a6801e66800ea6a00b99017809e003a00799a007802e6600b99800e801e9a6801e00ba69802e9a6027800ea804e9a4003e037a003a69809e003a9a802e66003aa6a00b82ee660bb9980dc05e800e801e82ec04ea6a404ea6a682ec04ea3ff99a8ffc1ae641ae6404ea3ff99a8ffc1ae9a41ae9a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c286 : K l249 l244 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c287 : K l251 l250 1048577 := page (size:=294) (bits:=0x834c00e10783fc01e82ec04e9a404e9a682ec04ea6a404ea6a401e14b82ec04ea6a404ea6a06b9982ec04eaa6a06ba45f01b9901b99a45f01b9901b99013aa917c06e6406e64852e0bb013aa9a81ae917c06ea9aa406ea9aa9004eaa45f01ba463a9a9a463a8a5e66a2979901ba463a8a5e66a297a69020ff007a0bb013a9d6e9a6a06ba01b99a01b99013a9d6e806e66806e6400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c288 : K l254 l252 2097153 := page (size:=469) (bits:=0x841e007802e0bb84fea9aa613faa45f01b9901b99aa45f01b968e4630cf8cee9a633ba690cf8cee9a633ba6a64630cfa62ba69a62ba16399a163990cfa62ba3931639916399a3931639916399a62ba163a69a163a9a9968e4630cf8ceea3931639916399a8e4c58e6458e6633ba858e9a6a163aa6a90cf8ceea393163a69163a69a8e4c58ea62799a989e6458ea41f99a907e9a633ba858ea5a7aa6aa6be9a4001b968e4630cf8ceea3931639916399a8e4c58ea6a458ea6a633ba858ea5a799a969e640cf8ceea393163a969d89e6589e66a5a7627a6589e9a458ea5a741fa6941fa69a969d07ea6a507ea6a4000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c289 : K l253 l255 2097153 := page (size:=146) (bits:=0x841e007a0bb01399013984fe6682ec04e13f9984fe6404e13f9984fe66007a0bb01384fe6984fe9a404e13fa6984fe9a682ec04e13fa6a613fa06b99a06b9901384fea6a613fa06b99a06ba69) (by decide +kernel)
theorem c290 : K l253 l252 2097153 := B (p:=4194271) (by decide) c288 c289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c291 : K l248 l256 2097153 := page (size:=333) (bits:=0xe10783fc01e9a401e14b99852e60bb013990139983fc01e9a0bb0139901399007852e0bb013990139982ec04e6404e6614b82ec04e6404e660bb0139901399841e0ff007802e0bb9982ee6600b82ee660bb99007852c02e0bb9982ee6402e0bb9982ee9a614b00b82ee660bba6900b82ee9a60bba6983fc01e00b82ee660bba69802e0bba6982ee9a401e14b00b82ee9a60bba6900b82ee9a982eea6a614b00b82eea6a60bba9a900b82eea6a982eea9aa0a799) (by decide +kernel)
theorem c292 : K l248 l252 2097153 := B (p:=2619391) (by decide) c290 c291
theorem c293 : K l248 l252 1048577 := W (by decide +kernel) c292
theorem c294 : K l248 l250 1048577 := B (p:=2096893) (by decide) c287 c293
theorem c295 : K l248 l250 524289 := W (by decide +kernel) c294
theorem c296 : K l248 l244 524289 := B (p:=1048573) (by decide) c286 c295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c297 : K l258 l257 524289 := page (size:=454) (bits:=0xa0d3003841e0ff967e6614b9983fe59f99852e0bb013990139982ec04e6404e6610783fe59f00b82ee660bb9900b82ee660bb99852c02e0bb9982ee6402e0bb9982ee9a60ff967c02e0bb9982ee9a402e0bb9a60bba69852c02e0bba6982ee9a402e0bba6a60bba9a9003841ea0bb01399013984fe66a0bb01384fe6984fe9a404e13fa6984fe9a6107a00b82ee13faa6a984fea917c30c06e6406e6430c06e6406e66a917c30c06e5a3918e33ba698cee9a6463a62ba69a62ba69968e4638ceea6a633ba858e66a16399006e5a3918e33ba9a98ceea6a1639900c301b968e4638ceea6a163998ceea16399a858ea6a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c298 : K l247 l259 524289 := page (size:=97) (bits:=0x2834c00e10783fc01e6401e660ff0079900799841e0ff007990079983fc01e6401e6400e107801e6600799841e0079802e66007802e6600b99) (by decide +kernel)
theorem c299 : K l247 l257 524289 := B (p:=1048573) (by decide) c297 c298
theorem c300 : K l247 l244 524289 := B (p:=1048447) (by decide) c296 c299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c301 : K l263 l260 1048577 := page (size:=454) (bits:=0x20d30e7003879e0ffa0bb0139901399852e0bb0139a404e9a60bb013a69013a69a82ec04e9a404e9a61e783fe00b82ee9d7e5a982ee9d7e66a614b00b82ee9d7e80f3ff993ff998ffe9a6a80f3ffa693ffa6806e660bba75fa03cffe8a70a7830c06e55799955e6406e55799955e660c301b955e665579901b955e66557a6429e0c301ba6901ba6a60c301ba69a6e6406ea6a60a7830c06e9a6e669a6e6406ea6a60c301ba69b99a69b9901ba9aa6de64ffe8a70a7806ea6a601ba9aa6ce6429e01ba9aa601baa6aa60a7806eaa6aaa400003a0ffa0bb013850e9a6143a681ae6404e143a69d6e5850e81ae6681ae640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c302 : K l262 l264 1048577 := page (size:=314) (bits:=0x20d30e7003879e0ffa614b99a9879e0ff802e6614b00b82ee660bb9900b82ee660bb99a00b82ee660bb99003a0ffa614b82ec04e6404e660bb0139901399a0ff802e0bb9982ee6614b00b82ee14399850e660bb850e661439900b82ee14399850e660bb850e66143990e7003aa0bb0139901399a802e0bb932c4fe644fe664cb13f9913f9982ee4cb13f9913f99932c4fe644fe6400ea82ec04e13f143991439984fc50e6450e6404e13f143991439984fc50e6450e64) (by decide +kernel)
theorem c303 : K l262 l260 1048577 := B (p:=2096893) (by decide) c301 c302
theorem c304 : K l262 l260 524289 := W (by decide +kernel) c303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c305 : K l261 l265 524289 := page (size:=318) (bits:=0x809e0d30e7003879e0ff0079900799801e661e783fc01e6401e6600799003a0ff0079900799a0ff00799007990e7003a00799a00799003a00799a007802e6600b99834c39c00e1e783fc01e6401e6600799879e0ff0079802e6401e14b00b9900b99852c02e6402e66007802e6600b99003a0ff00799007852e6614b99a0ff007802e6600b99007852c02e6402e6614b00b9900b990e7003a007a69a007802e6600b99003a007a69a007802e0bb9982ee6600b82ee660bb99) (by decide +kernel)
theorem c306 : K l261 l260 524289 := B (p:=1048573) (by decide) c304 c305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c307 : K l246 l266 524289 := page (size:=113) (bits:=0x5e834c39c00e1e799879e6400e9a439c00e9a00799003a6801e66834c39c00e1e783fe669879e0ff99a400e83fe6683fe6439c00ea6a400ea6a00b99) (by decide +kernel)
theorem c308 : K l246 l260 524289 := B (p:=1048447) (by decide) c306 c307
theorem c309 : K l246 l244 524289 := B (p:=867871) (by decide) c300 c308
theorem c310 : K l246 l244 262145 := W (by decide +kernel) c309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c311 : K l245 l267 262145 := page (size:=191) (bits:=0x217b037a0d30e700399003990e70039900399809e0d30e7003879e5879e6400e690e7003a69003a69834c39c00e1e799879e6400e9a439c00e9a400e9a40de834c00e610799003841e6610799809e0d3003841e6610799003841e6610799834c00e10799841e6400e1079a6107a69) (by decide +kernel)
theorem c312 : K l245 l244 262145 := B (p:=524287) (by decide) c310 c311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c313 : K l270 l268 524289 := page (size:=288) (bits:=0xdc05e834c00e10799841e6400e10799841e66834c00e10799841e6400e10799841e69017809e0d3003841e6610799003841e661079801e660d3003841e66107983fc01e6401e6400e107801e6600799841e00799801e66027834c00e10783fe660ff99841e0ff9983fe6400e107a69841e9a00b99834c00e10783fe660ff99841e0ff9852c02e6402e660ff802e6614b00b9900b99003841ea6a6107a00b99a00ba69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c314 : K l269 l271 524289 := page (size:=236) (bits:=0xdc05e834c39c00e6400e6439c00e6900399a0d30e7003879e661e799003a690e7003a69003a69017809e0d30e7003879e661e799003a690e7003a69003a69834c39c00e1e799879e6400e9a439c00e9a400e9a6027834c39c00e1e799879e6400e9a439c00e9a400e9a60d30e7003879e661e783fe66400e9a0ff990e7003a9a9003a9a9) (by decide +kernel)
theorem c315 : K l269 l268 524289 := B (p:=867871) (by decide) c313 c314
theorem c316 : K l269 l268 262145 := W (by decide +kernel) c315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c317 : K l230 l272 262145 := page (size:=118) (bits:=0x217b037a0d30e700399003990e70039900399809e0d30e700399003990e70039900399834c39c00e6400e6439c00e6400e640de834c00e6400e66027834c00e6400e660d30039900399) (by decide +kernel)
theorem c318 : K l230 l268 262145 := B (p:=524287) (by decide) c316 c317
theorem c319 : K l230 l244 262145 := B (p:=499423) (by decide) c312 c318
theorem c320 : K l230 l242 262145 := B (p:=378583) (by decide) c285 c319
theorem c321 : K l230 l242 131073 := W (by decide +kernel) c320
theorem c322 : K l230 l232 131073 := B (p:=262111) (by decide) c284 c321
theorem c323 : K l230 l229 131073 := B (p:=216967) (by decide) c274 c322
theorem c324 : K l230 l229 65537 := W (by decide +kernel) c323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c325 : K l274 l273 131073 := page (size:=245) (bits:=0xfe2fb00f80de9809e66037017a69017809e60d399809e0d399834e6403e037a60279980dc05e834e66834e6405e027834e660d399809e0d399834e698bec17c03ea6017a0d399a0d3a6900fa834e66017a0d3a69a0d3a0ff99aa417c03ea0d399805e834e9a00799a0d3a0ff99aa403ea0d3a69805e834e83fc01e82eea6a900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c326 : K l276 l275 131073 := page (size:=299) (bits:=0x930cbec17c03e17ba6985ec05e9a0d30e79439e5017a6834e6403e17ba6985ec05e834c39e6439e66834c39e6439e6405e834e66834e6417c03e17ba6985ec05e834c39e6439e66834c39e6439e6405e834e66834e6403e17ba0d30e79439e5a0d39985ec05e834c39e6439e66834c39e1e796439e9a405e834e610799a0d3841e66107992fb05f00fa9805ea6a403ea6017a9aa417c03ea6017a9aa403ea9805ea9aa9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c327 : K l225 l277 131073 := page (size:=202) (bits:=0x930cbec03e17b0379809e640de6617b037017a69017809e6602799037017a69017809e660279900f85ec0de9809e640de9809e6617b037017a69017809e6602799037017a69017809e66027992fb00f80de60279980dc05e9a405e02799809e6403e037a60279980dc05e9a405e0279a6027a69) (by decide +kernel)
theorem c328 : K l225 l275 131073 := B (p:=262111) (by decide) c326 c327
theorem c329 : K l225 l273 131073 := B (p:=216967) (by decide) c325 c328
theorem c330 : K l225 l273 65537 := W (by decide +kernel) c329
theorem c331 : K l225 l229 65537 := B (p:=131071) (by decide) c324 c330
theorem c332 : K l225 l229 32769 := W (by decide +kernel) c331
theorem c333 : K l225 l227 32769 := B (p:=40927) (by decide) c273 c332
theorem c334 : K l225 l227 16385 := W (by decide +kernel) c333
theorem c335 : K l225 l227 8193 := W (by decide +kernel) c334
theorem c336 : K l225 l223 8193 := B (p:=16381) (by decide) c272 c335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c337 : K l280 l278 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c338 : K l283 l281 131073 := page (size:=173) (bits:=0x82e00fa834c4ec00e6400e644ec00e6400e66017a0d313b003a69003a6913b003a69003a69a0d313b003a69003a683fe644ec00ea6a400ea6a600fa834c00e83fe6683fe614b05700b9900b9905700b9900b99003a815e66a05700b9900b9a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c339 : K l285 l284 131073 := page (size:=303) (bits:=0x24c300f85ee834c39c00e6400e6439c00e6400e66834c00e6400e6617b017a0d30e7003879e661e799003a690e7003a69003a69a0d30e7003879e661e799003a690e7003a69003a69017a0d3003841e6610799003841e661079801e66834c00e10783fe660ff99841e0ff9983fe6400e107a69841e9a05700b9900b9900fa800e9a6017a003a00799a007815c02e6402e6605700b9900b99a003a815e013913e6644f99804e44f99913e64) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c340 : K l282 l286 131073 := page (size:=197) (bits:=0x24c300f85ee9a617b017a0d30e713b003990039913b00399003990e713b003990039913b0039900399a0d30e713b003990039913b00399003990e713b003990039913b0039900399017a0d313b003990039913b0039900399a0d313b003990039913b003990039900fa9805e84ec00e6400e6684ec00e6400e69) (by decide +kernel)
theorem c341 : K l282 l284 131073 := B (p:=249727) (by decide) c339 c340
theorem c342 : K l282 l281 131073 := B (p:=216967) (by decide) c338 c341
theorem c343 : K l282 l281 65537 := W (by decide +kernel) c342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c344 : K l279 l287 65537 := page (size:=109) (bits:=0x233720b930c03e17b9985ec05e690179a403e9805e9a64c300f85ee9985ec05e9a405e9a403ea6017a6920b803e9805e9a600fa9805e9a0d399) (by decide +kernel)
theorem c345 : K l279 l281 65537 := B (p:=131071) (by decide) c343 c344
theorem c346 : K l279 l281 32769 := W (by decide +kernel) c345
theorem c347 : K l279 l278 32769 := B (p:=40927) (by decide) c337 c346
theorem c348 : K l279 l278 16385 := W (by decide +kernel) c347
theorem c349 : K l279 l278 8193 := W (by decide +kernel) c348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c350 : K l289 l288 32769 := page (size:=468) (bits:=0x260b0238cdc82c0fe605f00f9900f9903f803e6605f00f9900f9920b03f9817c03e6403e640fe00f99817c03e6403e6633720b03f803e6605f00f9900f9903f803e6605f00f9900f9920b03f803e6605f00f9900f9903f803e6605f00f9900f9805e6408e33720b03f803e6605f00f9900f9903f803e6605f00f9900f985ec05e6520b03f803e6605f00f9900f9903f803e6605f00f9900f9805e6633720b03f803e617b0370179901799605f00f85ee585ec05e6405e6403e17b9617b017990179903f803e17b03799617b03701799017990370179901799817c03e17b9985ec05e6405e6403e17b9985ec05e6405e6482c0fe00f980dc05e6405e6605f00fa60179900fa60179903f803e0379980dc05e6405e6605f00fa60179900fa601799) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c351 : K l224 l290 32769 := page (size:=50) (bits:=0x20238cdc82c0fe640fe6482c0fe640fe6633720b03f9903f9920b03f9903f99) (by decide +kernel)
theorem c352 : K l224 l288 32769 := B (p:=40927) (by decide) c350 c351
theorem c353 : K l224 l288 16385 := W (by decide +kernel) c352
theorem c354 : K l224 l288 8193 := W (by decide +kernel) c353
theorem c355 : K l224 l278 8193 := B (p:=16381) (by decide) c349 c354
theorem c356 : K l224 l223 8193 := B (p:=15607) (by decide) c336 c355
theorem c357 : K l224 l223 4097 := W (by decide +kernel) c356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c358 : K l221 l291 4097 := page (size:=47) (bits:=0x2217a2e79982c08e6408e668b9e02399982c08e63379408e633799) (by decide +kernel)
theorem c359 : K l221 l223 4097 := B (p:=8191) (by decide) c357 c358
theorem c360 : K l221 l223 2049 := W (by decide +kernel) c359
theorem c361 : K l221 l219 2049 := B (p:=2557) (by decide) c271 c360
theorem c362 : K l221 l219 1025 := W (by decide +kernel) c361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c363 : K l294 l292 4097 := page (size:=13) (bits:=0x29304baa023990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c364 : K l298 l295 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c365 : K l300 l299 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c366 : K l302 l301 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c367 : K l304 l303 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c368 : K l306 l305 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c369 : K l308 l307 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c370 : K l310 l309 131073 := page (size:=171) (bits:=0x261f81359b05f00f85ee839e267868e2b7237a69237a698adc8de9a48de9a61a32838ade9a62b7a6a4a0e2b7a2bb99a2bb998ade8aee668aee9a6267868e237a14399a1439a6237a2bb143a9aa450ea9aa81701ba6901ba690000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c371 : K l312 l311 262145 := page (size:=97) (bits:=0x204c03e037a4c7a1a399a1a399809e4c7a1a3a69a1a39d5e932e06e666932e06e9a699d5e932caeea6a92bbaa6a806e6900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c372 : K l314 l313 262145 := page (size:=119) (bits:=0x166c03e037a899e66027a2679d8e2379988de66763283a69283a6a6899e76388dea6a6237aa6a8ffe66763283aa7678ffe663ff81fa68239981fa68239900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c373 : K l316 l315 262145 := page (size:=320) (bits:=0x3e17b037a0e7a69809e0e7a1a399a1a399839e868e9a6868e9a40dea107868e661a399809e841e1a3a5aba655b99a5ab8aeea9aa45f01b9901b998aed56ea917da8c06e6901ba696a301ba6901ba690085ec0dc05e839e868c01e96ae6696ae6401e96ae2bb998aed56e6556e6696ae2bb998aed56e6556e66868c01e96ae143a9aa614355baa6236a301b9901b996a301b9901b99aa62301ba6a406e9a955baa6a301ba9a901ba9a9000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c374 : K l319 l317 524289 := page (size:=335) (bits:=0x37017a841c99e1a30079900799868ca0c01e6401e64a0c01e6401e69267868c01e6401e661a328300799007a69283007a69007a69a841c99e1a388de9a988de8aee69a2bba69868ca0ea9d9e66aaa4267868e237aa6aa4005e027a107267868c01e237a6a6237a9a900788de8aee69a2bba6988de8aee9a9bb99a2bbaa6a917c06e6406e661a3283007aa76799aa767a9a07e9a08e6401eaaa4099e1a300788dea9aa988deaaa05c06e6901b9a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c375 : K l318 l320 524289 := page (size:=462) (bits:=0x37017a0e7899e6626799a0e7899e1a399868ca0e64a0e66267868e661a3283992839a405e027839e267868c01e6401e661a328300799007992830079900799899e1a30079900799868ca0c01e6401e692830079a401e9a60e7899e1a300788de662379900788de6623799868ca0c01e9a401e9a4a0c01e9a401e9a6267868c01e2379988de6401e2379988de69868ca0c01e9a9007a9a9283007a9a9007a9a9809e0e7899e1a388de9a6237a69868ca0ea6a4cb81b95283a932caee64aee66a4cb2bb9a4aee69899e1a388de850e66850e9a6237a2bb143a76ba669dae9a450e9dae9a69daea05c30c06e9a406e9a430c06e9a406e9a0cf99a01ba6833e640) (by decide +kernel)
theorem c376 : K l318 l317 524289 := B (p:=867871) (by decide) c374 c375
theorem c377 : K l318 l317 262145 := W (by decide +kernel) c376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c378 : K l297 l321 262145 := page (size:=79) (bits:=0x217b037a0e799809e0e7899e6660e7899e6626799037a9809e841c99e6499e66841c99e6499e61a32839928399) (by decide +kernel)
theorem c379 : K l297 l317 262145 := B (p:=524287) (by decide) c377 c378
theorem c380 : K l297 l315 262145 := B (p:=499711) (by decide) c373 c379
theorem c381 : K l297 l313 262145 := B (p:=378361) (by decide) c372 c380
theorem c382 : K l297 l311 262145 := B (p:=357703) (by decide) c371 c381
theorem c383 : K l297 l311 131073 := W (by decide +kernel) c382
theorem c384 : K l297 l309 131073 := B (p:=262111) (by decide) c370 c383
theorem c385 : K l297 l307 131073 := B (p:=216967) (by decide) c369 c384
theorem c386 : K l297 l307 65537 := W (by decide +kernel) c385
theorem c387 : K l297 l305 65537 := B (p:=131071) (by decide) c368 c386
theorem c388 : K l297 l303 65537 := B (p:=72223) (by decide) c367 c387
theorem c389 : K l297 l303 32769 := W (by decide +kernel) c388
theorem c390 : K l297 l301 32769 := B (p:=40903) (by decide) c366 c389
theorem c391 : K l297 l301 16385 := W (by decide +kernel) c390
theorem c392 : K l297 l299 16385 := B (p:=31231) (by decide) c365 c391
theorem c393 : K l297 l299 8193 := W (by decide +kernel) c392
theorem c394 : K l297 l295 8193 := B (p:=16381) (by decide) c364 c393
theorem c395 : K l297 l295 4097 := W (by decide +kernel) c394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c396 : K l296 l322 4097 := page (size:=60) (bits:=0x288ce4479a7c08e6408e6669f02398cde6408e69911e02398cde660238cde6633799) (by decide +kernel)
theorem c397 : K l296 l295 4097 := B (p:=8191) (by decide) c395 c396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c398 : K l293 l323 4097 := page (size:=59) (bits:=0x12e88ce9a604788ce9a7c08e65a0239988ce9a7c08e6408e66808e3379633799) (by decide +kernel)
theorem c399 : K l293 l295 4097 := B (p:=5113) (by decide) c397 c398
theorem c400 : K l293 l292 4097 := B (p:=4513) (by decide) c363 c399
theorem c401 : K l293 l292 2049 := W (by decide +kernel) c400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c402 : K l220 l324 2049 := page (size:=41) (bits:=0x954c12e88ce6604788ce662339904ba9811e9a2e799) (by decide +kernel)
theorem c403 : K l220 l292 2049 := B (p:=2557) (by decide) c401 c402
theorem c404 : K l220 l292 1025 := W (by decide +kernel) c403
theorem c405 : K l220 l219 1025 := B (p:=1951) (by decide) c362 c404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c406 : K l207 l325 1025 := page (size:=138) (bits:=0x84e954cc2c12e64ff047990479904ba60479930b04b9811e6412e9811e668c2c12e4ff217992179993fc85c11e618799047861e66187992170479916e6411e45b99916e6412e2179a6217047a69047a69) (by decide +kernel)
theorem c407 : K l207 l219 1025 := B (p:=1279) (by decide) c405 c406
theorem c408 : K l207 l219 513 := W (by decide +kernel) c407
theorem c409 : K l207 l206 513 := B (p:=739) (by decide) c270 c408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c410 : K l204 l326 513 := page (size:=286) (bits:=0x3cb86ac84e954cc2c12e6412e65a30b04b9904b99213881e55304b9904b99954ca4c12e6333047990479904b98ccc11e6411e64a4c12e6333047990479904b98ccc11e6411e66207812e6333217047990479921704799047998a4c12e33321799217998ccc85c11e6411e6485c11e6411e6904b8ccc85e6485e663332170479a411e9a485c11e9a411e9a6213a04b98ccc11e6411e66812e33321799217998ccc85c11e6411e6485c11e69047a69) (by decide +kernel)
theorem c411 : K l204 l206 513 := B (p:=733) (by decide) c409 c410
theorem c412 : K l204 l206 257 := W (by decide +kernel) c411
theorem c413 : K l204 l203 257 := B (p:=487) (by decide) c252 c412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c414 : K l197 l327 257 := page (size:=195) (bits:=0xeb8f2d19e1ab35f213a69213a6935f213881e6620799213881e6620799884e9a635f213a69213a698f2d19e1ab35fa68c2c12e6412e64d7e207812e6629304b9904b99881e04b998a4c12e6113047990479904b9844c11e6411e66a9bf04b9904b998d7e812e66812e61130479904799) (by decide +kernel)
theorem c415 : K l197 l203 257 := B (p:=367) (by decide) c413 c414
theorem c416 : K l197 l203 129 := W (by decide +kernel) c415
theorem c417 : K l197 l201 129 := B (p:=229) (by decide) c251 c416
theorem c418 : K l197 l201 65 := W (by decide +kernel) c417
theorem c419 : K l197 l199 65 := B (p:=127) (by decide) c250 c418
theorem c420 : K l197 l192 65 := B (p:=73) (by decide) c249 c419
theorem c421 : K l197 l192 33 := W (by decide +kernel) c420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c422 : K l331 l328 129 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c423 : K l333 l332 257 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c424 : K l335 l334 513 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c425 : K l337 l336 513 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c426 : K l339 l338 513 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c427 : K l341 l340 1025 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c428 : K l343 l342 1025 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c429 : K l345 l344 1025 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c430 : K l347 l346 2049 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c431 : K l349 l348 2049 := page (size:=411) (bits:=0x230b9c776f04b869cf4e2271879cb8e1e2bf1c702382de00f99803e660b7803e6397253017995803e39796397017990179902382de00f9849ce5c05e653970179901799803e12739794e5e661273970179901799397017990179982de00f849ce5e64e5e6612739701799017993970179901799803e127397a64e5e9a6127397017a69017a69397017a69017a691c7023a00f99a00fa601799023a00f849e661270179a405e9a6803e127a6800e66127017a00399a00399017a00384ce6613399a00384ce6613399808e0b7803e9805e6600fa9805e9a982de00fa9805e800e66800e6600fa800ea6a00b9900000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c432 : K l352 l350 4097 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c433 : K l354 l353 4097 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c434 : K l357 l355 4097 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c435 : K l359 l358 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c436 : K l361 l360 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c437 : K l363 l362 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c438 : K l365 l364 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c439 : K l367 l366 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c440 : K l369 l368 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c441 : K l371 l370 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c442 : K l373 l372 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c443 : K l375 l374 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c444 : K l377 l376 65537 := page (size:=93) (bits:=0x2ac08e0b7872c03e12724f8d8e02b8a6e3478a1e01f990ae5807cb1e64b1e42b9642b99a90ae6633f8a1e427a343a73e9a6a01b99000000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c445 : K l379 l378 65537 := page (size:=186) (bits:=0x2382de00f894c93e363077a29b99a29b81ee6633f07b9907b9862e5077a831e66a07b862e988ee69862ea623ba9a981de843e0c799831e18b99a6843e07b862e01f49fa36799a36799a367a6601f23baa6aa2ae648eeaa01b986be64024f85beaa400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c446 : K l382 l380 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c447 : K l384 l383 131073 := page (size:=90) (bits:=0x200f893e363800e29ba043998cfe043909c04e6404e666043804e6698a6e802e01f99807e6633f802e427a6a6427a9a900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c448 : K l387 l385 262145 := page (size:=391) (bits:=0x224f01781de0af003a31f0c7007810e6604399007a69007810e66043804e6668c7c31c01e00b934e664d399802e4d399934e6401e00ba69802e83ee6683ee6401e00ba690ae5802e90ae6690ae6400e831c01e043934c04e6404e664d399810e4d301390ae590ae6404e9a64d3a69007a01383ee660fb99a01383ee660fb9a6831c01e00b934e42b883e9a620fa69aa9934e42b883e9a9d57c29e601b9990a79806e66829e01b99806e6620fa55f0a7806e65af99806e5af9996be6601b996be66829e01b96bea6a65afaa6a9806e5afaa9aaa4000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c449 : K l386 l388 262145 := page (size:=281) (bits:=0x893e07782bc00e9a400e9a60af003a681ee6400e81ee6681ee6607782bc00e10f8c7c31e66631f0c7999843e31f0c79998c7c31e66400e10f831e660c799843e0c799831e660af003843e07b810e660439981ee04399810e6610f81ee00b99802e9a607b802e9a600ba69003843e07b810e66043804e66981ee043804e669810e01399a610f81ee00ba9a9802ea6a3679981ee00baa6aa4) (by decide +kernel)
theorem c450 : K l386 l385 262145 := B (p:=524287) (by decide) c448 c449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c451 : K l391 l389 524289 := page (size:=203) (bits:=0x93c05e16f800e816c01e65a00799853c00e816c01e6900799a007802e6600b99003a05b007a69007a69a007802e9a600ba6985be003a05ba69a802e9a401785be003843e05b007a69007a69816c01e9a01399007a6a610f801e00ba69802e9a6007802ea6a600ba9a90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c452 : K l393 l392 524289 := page (size:=272) (bits:=0x93c05e363800e29b801e6633f00799007998a6e007998cfc01e6401e66003a00799a007802e6600b998d8e0038a6e810e58cfe04399810e6629ba00b998cfe00b9909e6600ba69800ea043804eaa6a06ba0c301b980be6406e602f99a0c301b80be6602f9901b80be6602f990017a003843e007810e6604399801e04399810e6610f801e00b99802e66007802e601f99802e01f99807e64) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c453 : K l397 l394 1048577 := page (size:=253) (bits:=0x86cc00e10fa043900c04e96ccd9e9a4d9ea6a696ccd9e06ba6981ae9a0c301b9901b9936781ae830c06e6406e66830c06e662f02f99406e662f02f99981ae830c06e9a406e9a6830c06e9a901ba6a404e8d9ea0c301b98bc0be1cf99a6998bc0be1cf99a9a406e62f02f873e669a662f02f873e9a6a6a42403a5b3a830c06ea6a901baa6aa400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c454 : K l396 l398 1048577 := page (size:=399) (bits:=0x1de02b003843e0c705b866cbac10e656905ba69831c16e19b2eb0439999a416e9a610f831e19b00b9900b99802e660c7866c02e6402e6600b9807e6400e10fa05399a0539807c04e6404e6610fa05300b807e6601f9900b807e6601f99a05300b807e6601f847e5847e6402e01f847e5847e6601f847e6611f9980ac00e10f81ec16e043807c04e9a404e9a601fa69a01fa367968d9e6416e043807c04e8d9e668d9e6404e8d9e668d9e06b9981ae6601fa9aa6807e8d9e117a2acc8e6669a32399207b05b810e01f013a9a845c1ae641ae6404ea9a81ae69807ea9aa900) (by decide +kernel)
theorem c455 : K l396 l394 1048577 := B (p:=1074559) (by decide) c453 c454
theorem c456 : K l396 l394 524289 := W (by decide +kernel) c455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c457 : K l400 l399 1048577 := page (size:=245) (bits:=0x86cc00e10f801e660079810e5843e007802e6600b99801e00b99802e6400e1d310f801e04399810e66007810e013999810e01399a443e007810e01399a6043804e669801e043804e9a6a6043804e9a9aa61d310f801e00ba69802e9a4a399801e00ba4a399a4a399802e928e9a6928e9a443e007802ea367a66a367a0a799a0a7990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c458 : K l402 l401 1048577 := page (size:=401) (bits:=0x80ac00e10f81ec16c01e6401e6416c01e043960439401e6981ec16c01e0439604399007a6905b007810e6604399007a69843e07b007802e6600b99007802e6600b9981ec01e00b99802e6401e00b99802e6400e10f81ec01e05399814e6401e05399814e6607b007814e6605399007814e6605399843e07b007814c02e6402e6605300b9900b9807e6401e05300b9807e6402e01f99807e6605300b807e6601f9900b807e6601f9981ec01e05300b807e6601f9900b807e6601f99814c02e01f99807e6402e01f99807e6401e05300b807e6601f9900b807e6601f99814c02e01f99807e6402e01f9a601fa69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c459 : K l395 l403 1048577 := page (size:=104) (bits:=0x80ac00e10f831c16c01e6401e6416c01e65831c16c01e6401e6416c01e6401e6610f831c01e6401e660c70079900799003843e00799801e6610f801e6600799) (by decide +kernel)
theorem c460 : K l395 l401 1048577 := B (p:=1310719) (by decide) c458 c459
theorem c461 : K l395 l399 1048577 := B (p:=1074559) (by decide) c457 c460
theorem c462 : K l395 l399 524289 := W (by decide +kernel) c461
theorem c463 : K l395 l394 524289 := B (p:=1048573) (by decide) c456 c462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c464 : K l406 l404 1048577 := page (size:=71) (bits:=0x86cc00ea6a00b99003874e810e66810e01399a61d3a00ba69a00ba42ba69a42ba9a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c465 : K l408 l407 1048577 := page (size:=133) (bits:=0x7780ac00e831c16e6416e66831e19b00b99600b99003a814e66a05300b9900b9980ac00e81ec16e043804e669a905b810e0139aae59aae669aae5aa681ee00ba6aba69a6aba9a90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c466 : K l405 l409 1048577 := page (size:=375) (bits:=0x7780ac00e29b831c16e6416e58cfc31c16e6416e50c705b9905b9629b831e6633f0c7990c7990038a6e98cfe6629ba633f9980ac00e29b81ec16e6416e6633f07b05b9905b810e5a41ec16e04399a416e04399a629b81ee00b99802e6633f07b802e6600b9907b802e6600b990038a6e07b814e66053998cfc1ee05399814e641ee05399814e6013998a6e07b814c02e6402e6605300b9900b807e6601f998cfc1ee05300b909e664279900b909e6642799814c02e42799909e6402e42799909e6907b814c02e9a402e9a605300ba77399a7739900ba77399a77399) (by decide +kernel)
theorem c467 : K l405 l407 1048577 := B (p:=1158217) (by decide) c465 c466
theorem c468 : K l405 l404 1048577 := B (p:=1074559) (by decide) c464 c467
theorem c469 : K l405 l404 524289 := W (by decide +kernel) c468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c470 : K l390 l410 524289 := page (size:=355) (bits:=0x217336307780ac00e29b998a6e6400e29b998a6e6602b0038a6e07b05b00799416c01e6598a6e07b00799007998cfc1ec01e6401e641ec01e6401e6400e29b81ec01e6401e6633f07b007990079907b00799007998a6e07b00799007998cfc1ec01e6401e641ec01e6401e641de02b003a6831c01e65003a6801e6602b003a07b05b007990079905b0079900799a07b00799007802e6600b99003a07b007990079814e6681ec01e05300b9900b99814c02e6402e6401e05300b9900b99814c02e6402e661b3003a69003874e00799801e661d3801e6600799) (by decide +kernel)
theorem c471 : K l390 l404 524289 := B (p:=1048573) (by decide) c469 c470
theorem c472 : K l390 l394 524289 := B (p:=1015423) (by decide) c463 c471
theorem c473 : K l390 l392 524289 := B (p:=942079) (by decide) c452 c472
theorem c474 : K l390 l389 524289 := B (p:=741679) (by decide) c451 c473
theorem c475 : K l390 l389 262145 := W (by decide +kernel) c474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c476 : K l381 l411 262145 := page (size:=268) (bits:=0x894c4ac93e17336307780ac00e6400e6602b00398a6e50039907780ac00e6400e6602b003a69003a6986cc00e6400e6617307780ac00e610f990039843e6602b003843e6610f99003843e6610f9986cc00e610f99003874c43e6443e661d310f9910f9924f8d8e00399800e69a003843e6610f9924f85be00399853c00e9a400e9a616f800e10f99843e6614f003843e6610f99003843e605b9610fa69) (by decide +kernel)
theorem c477 : K l381 l389 262145 := B (p:=524287) (by decide) c475 c476
theorem c478 : K l381 l385 262145 := B (p:=429823) (by decide) c450 c477
theorem c479 : K l381 l385 131073 := W (by decide +kernel) c478
theorem c480 : K l381 l383 131073 := B (p:=235519) (by decide) c447 c479
theorem c481 : K l381 l380 131073 := B (p:=149503) (by decide) c446 c480
theorem c482 : K l381 l380 65537 := W (by decide +kernel) c481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c483 : K l413 l412 131073 := page (size:=313) (bits:=0x7ce00f84ac93e077875c0ae640ae580ae66077875c0ae640ae6602b9924fa9a984ac93c05e077875c0ae640ae6602ba6981de1d702ba6902ba6980ae9a405e077875c0ae10f99843e640ae10f99843e6602b843e6610f981ec01e6401e66077875c0ae10f831c76e560c71db95843e1db961db9902b843e9a610fa6980ae10f81ee6607b9a610f81ee05399814e6607b814e660539924f017aa6a9017a843e66a10fa6a600f893ea9a843ea6a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c484 : K l356 l414 131073 := page (size:=242) (bits:=0x1f3872c03e25312b24f85ccd8c1de65617307799493e36396924f99894c4ac93c05e1733630779907799985ccd8c1de641de66405e17307799985cc1de66493c05e363998d8e6405e9a493c05e16f9985be6405e16f9985be6403e24f81de6607799893c05e0779981de60af9901781de60af9981de0af9982be6600f893e36399a624f0178d8e9a6363a69017a9a9) (by decide +kernel)
theorem c485 : K l356 l412 131073 := B (p:=149503) (by decide) c483 c484
theorem c486 : K l356 l412 65537 := W (by decide +kernel) c485
theorem c487 : K l356 l380 65537 := B (p:=131071) (by decide) c482 c486
theorem c488 : K l356 l378 65537 := B (p:=94207) (by decide) c445 c487
theorem c489 : K l356 l376 65537 := B (p:=81919) (by decide) c444 c488
theorem c490 : K l356 l374 65537 := B (p:=74167) (by decide) c443 c489
theorem c491 : K l356 l374 32769 := W (by decide +kernel) c490
theorem c492 : K l356 l372 32769 := B (p:=63463) (by decide) c442 c491
theorem c493 : K l356 l370 32769 := B (p:=40639) (by decide) c441 c492
theorem c494 : K l356 l370 16385 := W (by decide +kernel) c493
theorem c495 : K l356 l368 16385 := B (p:=29209) (by decide) c440 c494
theorem c496 : K l356 l366 16385 := B (p:=26863) (by decide) c439 c495
theorem c497 : K l356 l364 16385 := B (p:=20479) (by decide) c438 c496
theorem c498 : K l356 l362 16385 := B (p:=18541) (by decide) c437 c497
theorem c499 : K l356 l362 8193 := W (by decide +kernel) c498
theorem c500 : K l356 l360 8193 := B (p:=10159) (by decide) c436 c499
theorem c501 : K l356 l358 8193 := B (p:=9343) (by decide) c435 c500
theorem c502 : K l356 l358 4097 := W (by decide +kernel) c501
theorem c503 : K l356 l355 4097 := B (p:=8191) (by decide) c434 c502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c504 : K l417 l415 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c505 : K l419 l418 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c506 : K l421 l420 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c507 : K l423 l422 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c508 : K l425 l424 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c509 : K l427 l426 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c510 : K l429 l428 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c511 : K l431 l430 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c512 : K l434 l432 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c513 : K l436 l435 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c514 : K l438 l437 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c515 : K l440 l439 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c516 : K l442 l441 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c517 : K l444 l443 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c518 : K l446 l445 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c519 : K l449 l447 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c520 : K l451 l450 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c521 : K l454 l452 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c522 : K l456 l455 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c523 : K l458 l457 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c524 : K l460 l459 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c525 : K l462 l461 4194305 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c526 : K l464 l463 8388609 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c527 : K l466 l465 8388609 := page (size:=465) (bits:=0x2848e89ae9d39d7093a09e2ee6af01b96de8bf0cf99665b7a2fc33e6433e66901ba9a9806e833e66833e662ee6af01b96de5030cf9a433e9a65039996de5030cfa690cfa69940e9a406e940e9a6940ea6a601ba5030cfa690cfa9a9a5030cfa9aa433ea9aaa68279abc06e5b709b833e6339998ce660cfa6909ba6a65b709b833e6339998ce660cfa6375bb956ee6698dd6ee656ee6426ea6a901b826ea6a5bb99826ea5bba66a5bba9a99abc06e5b709b940c33e63398de8e4e8b38b7a6b399a6b399a9a2ce2de9acd07e6507e669acd07e6507e66907e64000024e806e8af833e9a60cfa9a9a2be0cfa9aa60cfaa39399aaa9db9900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c528 : K l453 l467 8388609 := page (size:=28) (bits:=0xa123958e20f26b9999dde66a09399) (by decide +kernel)
theorem c529 : K l453 l465 8388609 := B (p:=16777183) (by decide) c527 c528
theorem c530 : K l453 l463 8388609 := B (p:=14598559) (by decide) c526 c529
theorem c531 : K l453 l463 4194305 := W (by decide +kernel) c530
theorem c532 : K l453 l461 4194305 := B (p:=5077759) (by decide) c525 c531
theorem c533 : K l453 l461 2097153 := W (by decide +kernel) c532
theorem c534 : K l453 l461 1048577 := W (by decide +kernel) c533
theorem c535 : K l453 l459 1048577 := B (p:=2096893) (by decide) c524 c534
theorem c536 : K l453 l457 1048577 := B (p:=2031103) (by decide) c523 c535
theorem c537 : K l453 l455 1048577 := B (p:=1310719) (by decide) c522 c536
theorem c538 : K l453 l455 524289 := W (by decide +kernel) c537
theorem c539 : K l453 l452 524289 := B (p:=1048573) (by decide) c521 c538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c540 : K l448 l468 524289 := page (size:=201) (bits:=0x1781dc0ee1df836e36b007990079987bc01e9a401e9a6801e9a61dfa033007a687dc48e5401e87dc48e5687dc48e66680cc01ea9aa9007aa9aaa8279903ba81ec01ea6a9007aa6aa481dc0ee1df836e36ba1f7123847e2cf26b9998b2e09399824e66a09399a824e6400) (by decide +kernel)
theorem c541 : K l448 l452 524289 := B (p:=1048447) (by decide) c539 c540
theorem c542 : K l448 l450 524289 := B (p:=942079) (by decide) c520 c541
theorem c543 : K l448 l447 524289 := B (p:=912409) (by decide) c519 c542
theorem c544 : K l448 l447 262145 := W (by decide +kernel) c543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c545 : K l433 l469 262145 := page (size:=206) (bits:=0x8aac4ac0de07703b877e0db99a61dfa6903ba9a981dc0ec09e836e66836e36b961ef99027a80ce66a0339903b027a81ee66a07ba69027a81ec0ce9a40ce9a6a07b033a9aa40cea9aa903780eea6a0339980ec09ea9aa9027a80ce9a900dea9809ea9aa63b99) (by decide +kernel)
theorem c546 : K l433 l447 262145 := B (p:=524287) (by decide) c544 c545
theorem c547 : K l433 l447 131073 := W (by decide +kernel) c546
theorem c548 : K l433 l445 131073 := B (p:=262111) (by decide) c518 c547
theorem c549 : K l433 l443 131073 := B (p:=235519) (by decide) c517 c548
theorem c550 : K l433 l441 131073 := B (p:=163819) (by decide) c516 c549
theorem c551 : K l433 l441 65537 := W (by decide +kernel) c550
theorem c552 : K l433 l439 65537 := B (p:=131071) (by decide) c515 c551
theorem c553 : K l433 l437 65537 := B (p:=126943) (by decide) c514 c552
theorem c554 : K l433 l435 65537 := B (p:=94207) (by decide) c513 c553
theorem c555 : K l433 l432 65537 := B (p:=81919) (by decide) c512 c554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c556 : K l472 l470 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c557 : K l474 l473 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c558 : K l476 l475 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c559 : K l478 l477 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c560 : K l480 l479 131073 := page (size:=357) (bits:=0x21cb05f00f849e03b80ae8d1c19e287837c07c46e511b999837c07cb1e64b1e64b1e6628708f807e6601f9908f807cb1e64b1e6601f2c7992c799067a11b99823e9a68d1e053837c07e8d0e2d70939962d70939909399a343824e9a6093a69842e343a6a6343a806e66a01ba69837c07e8d0e093a01b99a01b98b4c26e6426e66093a01b8b4e28b998a2e662d38a2e6628b99a01b8b4c26e28ba698a2e9a909b8a2ea6a628ba9aa62d309b8a2ea6a98a2ea9aa909b8a2eaa6aaa6b3a9aa40000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c561 : K l482 l481 262145 := page (size:=188) (bits:=0xf849c0de03b82be9a067960afa03399a0339980ec09e0afa06799a067a608f9982be819e9823e69a067aa608fa9a8d0e6409e0afa033a6a680cea9aa3439900de03b82be133819ea608fa6987fc19ea9823ea6a9067aa92133819eaa400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c562 : K l485 l483 524289 := page (size:=432) (bits:=0x3701780ee02b84ce067007a69007823e6608f9987fc19c01e9a0df01f11b9446e5401e08f99823e01f99807e6419c01e837c07c46e511b966837c07c46e6446e66401e08f807e6601f99823e01f99807e66133801e053837c07e6660df01f999814e0df01f999837c07e6661ff007814e0df01f9a660df01fa69842e66053837c07e9a610b99837c07e9a9842e69007814e0df01fa69842e660df01fa9a9842e9a6053837c07ea6a610ba6a60df01fa824e66a093a69842ea9aa01ba6980ae13380cc01e807e69a01fa69007a01fa69a01fa6a61ff033007a01fa9aa6807ea117a69001e807ea117a69000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c563 : K l489 l486 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c564 : K l491 l490 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c565 : K l494 l492 8388609 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c566 : K l493 l495 16777217 := page (size:=480) (bits:=0x14e0df01fa3438b5c24e6424e662d70939909399a343824e9a6093a69842e343a9a98d0ea0c301b9901b99a830c06e9a406e9a60df01fa343824e323830c06e6406e69806e698c8e0c301b826e6609b9901b826e6609b99806e09b99826e660938c8e0c301ba28b0cf990cf99a28b0cf990cf9901ba28b0cf990cf99a28b0cf990cf99806e8a2c33e690cfa69a28b0cfa690cfa698c8e0c301b826e28b0cfa690cfa698a2c33e9a433e9a9826e28b0cfa9a90cfa9a98a2c33ea6a433ea6b796a901b826e28b0cfa6a433ea6a628b0cfa9a90cfa9aa609b8a2c33ea6b799aa433ea6b799aa98a2c33ea6b78e4e669aaa433ea6b78e4e96fe6696fe66a900) (by decide +kernel)
theorem c567 : K l493 l495 8388609 := W (by decide +kernel) c566
theorem c568 : K l493 l492 8388609 := B (p:=11960173) (by decide) c565 c567
theorem c569 : K l493 l492 4194305 := W (by decide +kernel) c568
theorem c570 : K l493 l492 2097153 := W (by decide +kernel) c569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c571 : K l488 l496 2097153 := page (size:=95) (bits:=0x28d1c19e287837c07c46e6446e6660df01f2c7992c7992c7998a1c23e01f99807e6423e01f2c7992c799807cb1e64b1e6419e846e6608fa69) (by decide +kernel)
theorem c572 : K l488 l492 2097153 := B (p:=2991103) (by decide) c570 c571
theorem c573 : K l488 l492 1048577 := W (by decide +kernel) c572
theorem c574 : K l488 l490 1048577 := B (p:=2096893) (by decide) c564 c573
theorem c575 : K l488 l486 1048577 := B (p:=2031103) (by decide) c563 c574
theorem c576 : K l488 l486 524289 := W (by decide +kernel) c575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c577 : K l498 l497 1048577 := page (size:=328) (bits:=0x2780ae8d1c0cc01e287998a1e6401e287998a1e640cc01e9a401e9a68d1c0cc01e0539807e66053807e6601f99007814e01f99807e66053807e6601f99033007814e69814e9a401e053a69814e9a602ba3470330078a1e01f99807cb1e64b1e66287807e6601f2c7992c79a401e287807e6601f2c7992c79a6287807e9a601f2c7a692c7a69033007a9aa401ea9aa68d1c0cc01e053807e8d0e2d7998b5e99a343a806e66a01ba28b22f9922f99a28b22f9922f9900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c578 : K l487 l499 1048577 := page (size:=155) (bits:=0x9e02ba34706700799007990670079900799a3470079814e6401e6602ba3470670078a1e66287990078a1c23e6423e6628708f9908f99067007a69007823e6608f99a347007814e66053837c07e65837c07e66401e0539a6053a69) (by decide +kernel)
theorem c579 : K l487 l497 1048577 := B (p:=2031103) (by decide) c577 c578
theorem c580 : K l487 l497 524289 := W (by decide +kernel) c579
theorem c581 : K l487 l486 524289 := B (p:=1048573) (by decide) c576 c580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c582 : K l484 l500 524289 := page (size:=156) (bits:=0x1780ee02ba6980ae8d1c0cc01e6401e640cc01e6401e668d1c0cc01e6401e640cc01e6401e6603b80ae8d1c19e6419e668d1e6602ba3470338a1e6628799033a69a347033814e601f99814e01f99807e640ce0539a6053a69) (by decide +kernel)
theorem c583 : K l484 l486 524289 := B (p:=1048447) (by decide) c581 c582
theorem c584 : K l484 l483 524289 := B (p:=655351) (by decide) c562 c583
theorem c585 : K l484 l483 262145 := W (by decide +kernel) c584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c586 : K l471 l501 262145 := page (size:=401) (bits:=0x212703780ee02b9980ae9980ec09e02ba6980ae9a409e02ba6980ae9a40de03b80ae1339984ce6602b84ce66133987fc0ce640ce6603b02780ae133819e661ff067990679984ce987fe6602b84ce0679987fc19e6419e66133a61ff814e660539902780ae13380ce661ff03399033a6984ce0339814e661ff033814e6605399033814e660539980ae13380ce9a61ff033a69033a01f99a01f9984ce033814e01f99807e66053807e6601f9987fc0ce053807e69807e9a6053807e9a601fa6a40ce053807e9a601fa9a9814e01fa9aa601faa6aa01baa6a9) (by decide +kernel)
theorem c587 : K l471 l483 262145 := B (p:=524287) (by decide) c585 c586
theorem c588 : K l471 l481 262145 := B (p:=429823) (by decide) c561 c587
theorem c589 : K l471 l481 131073 := W (by decide +kernel) c588
theorem c590 : K l471 l479 131073 := B (p:=262111) (by decide) c560 c589
theorem c591 : K l471 l477 131073 := B (p:=149503) (by decide) c559 c590
theorem c592 : K l471 l477 65537 := W (by decide +kernel) c591
theorem c593 : K l471 l475 65537 := B (p:=131071) (by decide) c558 c592
theorem c594 : K l471 l473 65537 := B (p:=126943) (by decide) c557 c593
theorem c595 : K l471 l470 65537 := B (p:=94207) (by decide) c556 c594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c596 : K l504 l502 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c597 : K l506 l505 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c598 : K l508 l507 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c599 : K l510 l509 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c600 : K l513 l511 262145 := page (size:=289) (bits:=0x3e25381dc0ee836e2570c7067862e0df01f49f86de9a6a09399a91ac24e6424e6610ba46b99a46b99837c07c8eea4070939a424e66a407093a01b9a6806e09b99826e6424e806e9a6806e09ba69826e9a48eea09398fe01ba50799a507a69806ea9dee66a9deea77f4a7a9a94a7a9aa4023b842ea806e941e9a6941e98de66a90823e01f49fa901d1ae806e656796806e69a01ba6900000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c601 : K l516 l514 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c602 : K l518 l517 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c603 : K l520 l519 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c604 : K l522 l521 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c605 : K l524 l523 4194305 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c606 : K l526 l525 8388609 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c607 : K l528 l527 8388609 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c608 : K l530 l529 8388609 := page (size:=129) (bits:=0x1e22b08f807d27e883e40746ba2ef6bb01b98b4d59e66406e6406e69a2ef01b8b4e662d39901ba69a01ba69a806e2d356792ae664ab9992ae662d356792ae9a64aba6992ae9a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c609 : K l532 l531 8388609 := page (size:=387) (bits:=0x222b18b837c07d27e1b7a11740746b0939a9e6bb50b01b9901b9950b01b9901b99806e62d3567959a9e6bb50b01b98b4e77e78d59c26c0be640be6426c0be640be65426c0be640be6406e62d34af09b9909b994af09b9909b9950b01b9826c0be640be6406e6601b8b4d59c26e6509b998b4d59c26e6426e6426e6424e806e62d302f9902f99a01b8b4c26c0be640be6426c0be640be662d309b02f9902f9909b02f9902f99093a50b01b980be6406e64af99a50b01b826c0be640be6609b02f9902f9901b92bc26e6426e664af09b9909b9946b093a01ba69a01b826e6609b99093a01ba69a01b826e9a609ba69000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c610 : K l534 l533 16777217 := page (size:=102) (bits:=0x18b837c07d27e1b7a117093a69093a69aa01b99a824e806e02f9980be9a6806e09b02fa6902fa69826c0bea30e66a40bea30e66a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c611 : K l515 l535 16777217 := page (size:=432) (bits:=0x18b837c07d27e1b7883e6620f99a20f824e6609399a20f91ac24e6424e6609399842e20f91ae669883e46b9a9e59a9837c07c8ee883e407093a69093a69824e9a6883e407093a2ef6bb01b8b4e58b4e6406e6901ba69a2ef6bb01b8b4c26e6426e662d309b9909b9901b826e6609b9901b826e6609b99093a01ba69a01b826e9a609ba69824e806e2d3a9a98b4ea9aa423ba20f824e63f806e941e66941e9a601baa77b99aa77ba6a663f806e09b941e63398dea77f6439590e66a77f64399643970e666a9dfd90e5c3a6a6a9643970ea6a9aa900023b842e20fa806e941e9a6941e98de66a40) (by decide +kernel)
theorem c612 : K l515 l533 16777217 := B (p:=20968879) (by decide) c610 c611
theorem c613 : K l515 l533 8388609 := W (by decide +kernel) c612
theorem c614 : K l515 l531 8388609 := B (p:=16777183) (by decide) c609 c613
theorem c615 : K l515 l529 8388609 := B (p:=16121887) (by decide) c608 c614
theorem c616 : K l515 l527 8388609 := B (p:=10403839) (by decide) c607 c615
theorem c617 : K l515 l525 8388609 := B (p:=10076179) (by decide) c606 c616
theorem c618 : K l515 l525 4194305 := W (by decide +kernel) c617
theorem c619 : K l515 l523 4194305 := B (p:=5077759) (by decide) c605 c618
theorem c620 : K l515 l523 2097153 := W (by decide +kernel) c619
theorem c621 : K l515 l523 1048577 := W (by decide +kernel) c620
theorem c622 : K l515 l521 1048577 := B (p:=2031103) (by decide) c604 c621
theorem c623 : K l515 l519 1048577 := B (p:=1310719) (by decide) c603 c622
theorem c624 : K l515 l519 524289 := W (by decide +kernel) c623
theorem c625 : K l515 l517 524289 := B (p:=1048573) (by decide) c602 c624
theorem c626 : K l515 l514 524289 := B (p:=741679) (by decide) c601 c625
theorem c627 : K l515 l514 262145 := W (by decide +kernel) c626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c628 : K l512 l536 262145 := page (size:=96) (bits:=0x225381dc0ee836e66a0c7033990339903ba81ec19e6419e66a07b033862e6618b99033862e6618b9985bc0eeaa6a033aa6aa4) (by decide +kernel)
theorem c629 : K l512 l514 262145 := B (p:=524287) (by decide) c627 c628
theorem c630 : K l512 l511 262145 := B (p:=524221) (by decide) c600 c629
theorem c631 : K l512 l511 131073 := W (by decide +kernel) c630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c632 : K l539 l537 524289 := page (size:=306) (bits:=0xdc05e16f03ba9a903b853e9a00799853e80cc01e6401e6680cc01e6401e6616f03baa6a0339903b853ea6a9853e80cea6a680ceaa6aaa405e16f03b027a801e66a00799027a80cc01e6401e66a033007a69007a6903b027853e801e66801e9a614fa007a6a6801eaa6aa09399027853e80cc01ea6a401ea6a680cc01eaa6aaa401eaaa4216f03b027aa9aaa9027a80cea9aa90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c633 : K l541 l540 524289 := page (size:=452) (bits:=0x1781dc0ec09e836e66836e6409ea6a0c70330079900799033007990079903b027a9a81ec19c01e6401e6419c01e6401e6409ea07b03300799007990330079900799a81ec0cc01e6401e640cc01e618b9401e18b9618b9981dc0ec09e836e2570c706796587be66836e2570c7067999987be6409ea0c70339903399a831c0ce18b9618b99033a6903b027a81ec19e6419e66a07b067862e6608f99067862e6608f99027a81ec0ce18b99862e640ce18b99862e66a07b033862e01f49fa69a601f23ba6923ba69862e01f49fa69a601f23ba6923ba9a9033862e01f49fa69a9807c8eea6a48eea6a618b807d27ea6a6a39b9601f23baa6a8c8e648eeaa4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c634 : K l538 l542 524289 := page (size:=73) (bits:=0x5e07703b877e0db99a61dfa6903ba9a981dc0ee1df836e669877e9a40eea6a07b0339903399) (by decide +kernel)
theorem c635 : K l538 l540 524289 := B (p:=1048447) (by decide) c633 c634
theorem c636 : K l538 l537 524289 := B (p:=741679) (by decide) c632 c635
theorem c637 : K l538 l537 262145 := W (by decide +kernel) c636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c638 : K l503 l543 262145 := page (size:=136) (bits:=0x225303781dc0ee1df99877e640ee9a607703b027a69027a6903b027a6a409ea6a40de16f03ba6903b853e6614f9985bc0ec09e9a409e9a903b027853e9a614fa69027853e9a614fa69) (by decide +kernel)
theorem c639 : K l503 l537 262145 := B (p:=524287) (by decide) c637 c638
theorem c640 : K l503 l537 131073 := W (by decide +kernel) c639
theorem c641 : K l503 l511 131073 := B (p:=262111) (by decide) c631 c640
theorem c642 : K l503 l509 131073 := B (p:=163819) (by decide) c599 c641
theorem c643 : K l503 l507 131073 := B (p:=149503) (by decide) c598 c642
theorem c644 : K l503 l507 65537 := W (by decide +kernel) c643
theorem c645 : K l503 l505 65537 := B (p:=131071) (by decide) c597 c644
theorem c646 : K l503 l502 65537 := B (p:=126943) (by decide) c596 c645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c647 : K l547 l544 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c648 : K l549 l548 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c649 : K l551 l550 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c650 : K l553 l552 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c651 : K l555 l554 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c652 : K l557 l556 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c653 : K l559 l558 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c654 : K l561 l560 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c655 : K l563 l562 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c656 : K l565 l564 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c657 : K l567 l566 1048577 := page (size:=404) (bits:=0x202b003a07b05b087810e01f013a684be6404e84be6684be6601fa12f99a12f99810e01f013a9a845c1ae641ae6404ea9a81ae69807ea9aa9087a01fa12f845e6611799a12fa9a9016c21e043807c04e84be11799845e6684be11706b8d2e6634b9906b8d2e6634b99845c1ae9a41ae9a404e84be8d2e38f01b99638f01b996a38f01b9901b99a12f81ae34b806e2f302f95be9a6a902faa6a98bcc0be56fa9eb99a971e32e6632e66a971e640bea971e66a971e6478c7a698c7a69a90201fa12fa34ba79d5ac06e6406e6406e6601b99a95ac06e6901b9a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c658 : K l546 l568 1048577 := page (size:=439) (bits:=0x877c0ac00e831c16c21e19b2eb043995866cbac10e666421e9a416c21e9a421e9a6831c21e19b00b9900b99866c02e6402e6421e00b99802e601f99003a087814e660539807c7dc04e651f70139901399a087814c02e01f39f1f799939f1f7999807ce7c7de664e7c7de66402e01f39f1f799939f1f7999807ce7c7de664e7c7de9a69814c02e01f1f7991f799807c7de991f7a6900b807c7de9a47de9a601f1f7a691f7a6902b003a05b087810e66043807c04e6404e66421e9a01f99a087802e01f99807e69802e01fa69807e9a400e821e053807c04e9a404e9a601f013a69013a684be66053807c04e9a404ea6a601f013a9a9013a9a81ae64) (by decide +kernel)
theorem c659 : K l546 l566 1048577 := B (p:=1310719) (by decide) c657 c658
theorem c660 : K l546 l564 1048577 := B (p:=1074559) (by decide) c656 c659
theorem c661 : K l546 l564 524289 := W (by decide +kernel) c660
theorem c662 : K l546 l562 524289 := B (p:=1048447) (by decide) c655 c661
theorem c663 : K l546 l560 524289 := B (p:=942079) (by decide) c654 c662
theorem c664 : K l546 l558 524289 := B (p:=741679) (by decide) c653 c663
theorem c665 : K l546 l558 262145 := W (by decide +kernel) c664
theorem c666 : K l546 l556 262145 := B (p:=524287) (by decide) c652 c665
theorem c667 : K l546 l554 262145 := B (p:=429823) (by decide) c651 c666
theorem c668 : K l546 l554 131073 := W (by decide +kernel) c667
theorem c669 : K l546 l552 131073 := B (p:=262111) (by decide) c650 c668
theorem c670 : K l546 l550 131073 := B (p:=235519) (by decide) c649 c669
theorem c671 : K l546 l548 131073 := B (p:=163819) (by decide) c648 c670
theorem c672 : K l546 l544 131073 := B (p:=149503) (by decide) c647 c671
theorem c673 : K l546 l544 65537 := W (by decide +kernel) c672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c674 : K l571 l569 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c675 : K l573 l572 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c676 : K l575 l574 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c677 : K l577 l576 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c678 : K l579 l578 524289 := page (size:=13) (bits:=0xdea821e9a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c679 : K l581 l580 524289 := page (size:=380) (bits:=0x2077027875c0ae831c76c21e19b9619b9421e9a421e9a6876c21e05399814e6421e05399814e640ae821e21b99886e66821e21b053a6a414ea6a621b053a9a9053a9aa61d702ba0c71db087866e39f1239999866e12399a421ea6a421ea6a6876c21e0538e7e90cc4be644be66a639fa12fa69aa806e66053a90ce9efa69a90bc06e6406e6400ae821e21ba84be66a12f8e6e6639b99886ea9afce6e9a4e6e90bc06e6406e6690bc06e6406e64009e02ba07b087aa6a87ee6421ea87ec4be8d2c9be5689be644be8d2e66a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c680 : K l570 l582 524289 := page (size:=105) (bits:=0x81de1df1d702ba0c71db087995a1db087990879902ba08799a0879902ba08799a0879980ae81ec21e6421e69a07b087814e6605399087814e6605399) (by decide +kernel)
theorem c681 : K l570 l580 524289 := B (p:=1048447) (by decide) c679 c680
theorem c682 : K l570 l578 524289 := B (p:=942079) (by decide) c678 c681
theorem c683 : K l570 l578 262145 := W (by decide +kernel) c682
theorem c684 : K l570 l576 262145 := B (p:=524287) (by decide) c677 c683
theorem c685 : K l570 l576 131073 := W (by decide +kernel) c684
theorem c686 : K l570 l574 131073 := B (p:=262111) (by decide) c676 c685
theorem c687 : K l570 l572 131073 := B (p:=235519) (by decide) c675 c686
theorem c688 : K l570 l569 131073 := B (p:=163819) (by decide) c674 c687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c689 : K l584 l583 131073 := page (size:=170) (bits:=0x21cb00fa80ae9a6017a02ba087007a6807e6401e807e66807e66821c01e053807e9a601fa69814e01fa684be6601fa12f99a12f99007814e01fa6a601fa9a9814e01fa9aa601faa0ae9a4003ea0afa087aa6aa90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c690 : K l586 l585 131073 := page (size:=113) (bits:=0x3f803e037a9809ea6a6037017aa6a821e6405e027a821c01e6401e66a087007a69007a69809ea087a01f99a01f99205f00faa821e9a01f990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c691 : K l589 l587 262145 := page (size:=324) (bits:=0x5f00fa07782be9a60afa07b0879908799a07b0879908799805e07782be8c7c31c21c01e22b9988ae39f99a401e22ba6988ae9a421c01ea6a401ea6a421c01ea6a401ea6a6831c21c01e22b8e7e9a6a622b8e7e9a6a12f9900788aea6a988aea9aaa421c01ea0fb84be6612f99a83ee12fa6984bea6a401ea0fba9aa4000fa07782be8c7c31c21e9a421e9a9087a6a6831c21e8e7e9a6a9087a83ee612f99a83eea6a90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c692 : K l591 l590 262145 := page (size:=419) (bits:=0xf894c4ae17307780ae9a602ba6986ce9874e08799821e66a985bea614fa08799a087a69894c4ac05e17307780ae831c21c01e19b9619b99007866e6619b99087007a69007a69a087007814e660539807ce7e539f99007814e601f99814e01f99807e6602ba07b087007a01f083a684be6420e84be6684be66807c20e84be6684be1179611799083a12fa69a12fa6a401e807c20ea6a11799083aa6aa6807c20ea117a56b42f25b01b99496c06e6406e65a42f01b9901b990087007a01f083a12f845e6611799a12f845e9a6117a69083a12fa34b896c06e6406e6625b01b996a25b01b9901b990000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c693 : K l588 l592 262145 := page (size:=339) (bits:=0xf894c4ae17307780ae6602b9986ce66a616fa614fa69894c4ac05e17307780ae9a602ba07b08700799007990870079900799a07b0870079900799087007990079986ce9874e0870079900799821c01e6401e6617307780ae831c21e6421e66821e6602ba07b0879a421e9a681ec21e05399814e6421e05399814e661b3a08799874e087a6a6087a9aa405ea821c01e6401e66a821e9a405e16fa821c01e6401e6614fa087007a69007a69a087007a6a401ea6a616fa821e9a4) (by decide +kernel)
theorem c694 : K l588 l590 262145 := B (p:=524221) (by decide) c692 c693
theorem c695 : K l588 l587 262145 := B (p:=429823) (by decide) c691 c694
theorem c696 : K l588 l587 131073 := W (by decide +kernel) c695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c697 : K l594 l593 262145 := page (size:=247) (bits:=0x3e03781de1df0af9960af9981dc09e0af9982be6409e0af9982be6603701781de1df0af990af9982be9a6077877c2be9a42be9a60afa6901781dc09e0afa6982be9a409e0afa6982be9a07b0870079900799087007990079981dc09e0afa6982be9a0c7087990879902782be81ec21e6421e6681ec21e6421e660afa07b0879908799a07b087a69087a69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c698 : K l545 l595 262145 := page (size:=350) (bits:=0x3e25312b03785cc1de66617307702780ae580ae502780ae6602b9902799037a6027a6903785be6616f02799027853e6614f99894c4ac0dc05e173077877c0ae640ae6602b9986ce66173077877c0ae640ae6602b9986ce6405e17307702780ae6602b9902780ae6602b9902786ce661b39985cc1dc09e02b9980ae9902780ae9a602ba6902786ce61d39986ce9874e640dc05ea6a405e027a69809ea6a40dc05e16fa614f9985be9853e6901785bc09e9a409e14f9a614fa6985bc09e9a9027853e9a614fa69) (by decide +kernel)
theorem c699 : K l545 l593 262145 := B (p:=429823) (by decide) c697 c698
theorem c700 : K l545 l593 131073 := W (by decide +kernel) c699
theorem c701 : K l545 l587 131073 := B (p:=262111) (by decide) c696 c700
theorem c702 : K l545 l585 131073 := B (p:=235519) (by decide) c690 c701
theorem c703 : K l545 l583 131073 := B (p:=163819) (by decide) c689 c702
theorem c704 : K l545 l569 131073 := B (p:=149503) (by decide) c688 c703
theorem c705 : K l545 l569 65537 := W (by decide +kernel) c704
theorem c706 : K l545 l544 65537 := B (p:=131071) (by decide) c673 c705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c707 : K l599 l596 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c708 : K l601 l600 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c709 : K l603 l602 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c710 : K l606 l604 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c711 : K l608 l607 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c712 : K l610 l609 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c713 : K l612 l611 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c714 : K l614 l613 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c715 : K l616 l615 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c716 : K l618 l617 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c717 : K l620 l619 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c718 : K l622 l621 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c719 : K l624 l623 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c720 : K l626 l625 4194305 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c721 : K l628 l627 8388609 := page (size:=73) (bits:=0x5b007a013a9a9a013aa26f99a81ae26f806e682f99806e6989be01ba0be6682f99806e9a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c722 : K l630 l629 8388609 := page (size:=302) (bits:=0x5b007a01383ee9a60fba6824c1ae641ae66804e0fba09389bd43e6543e6626f99a09389bd43e38f01b9901b99806e6543e38f01b9901b99806e6626f8e3c06e6406e6638f01b9901b9983ee824c1ae26f806e6601b9989be01b9a33db0e5601b9a41ae26f806e66c309b99601b9826e6626f806e6c309b9909b999b0c26e6426e6601b826e6609b99001ea0fba093a01ba9a9a01b826e9e0e9a69e0e9a609ba783a9aa69e0eaa40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c723 : K l632 l631 8388609 := page (size:=249) (bits:=0x5b067007810e11b013a9a9013a9a9aa6043846c04ea09399a824c1ae5cb99972e641ae9a404eaa6a06ba01ba3df99a3dfa664b99a01ba3dfa8d3a68d7a69992eaa90aa093a01b9a33e5a01b826e6609b99007823e013aa6a06ba69804eaa38f01b897c54e6454e6625f153991539901b854e66153990067007aa824e9a01b990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c724 : K l634 l633 8388609 := page (size:=188) (bits:=0x19c01e87de87ecb3c83e664b3c83e66687ee6687de87ecb3e09399824e64b3e09399824e69a1fb824e9a01b99824e806e66806e609b99007823e1f7a2cf20fa69a6aa01b9987de8b3c83e9b1e01b854e66153999b2c06e15399854e69f39901b854e66153a6900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c725 : K l636 l635 8388609 := page (size:=58) (bits:=0x1e043804e87ee5a1fb99aa6043804e87ee9a687ee06b9981ae66aa9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c726 : K l639 l637 8388609 := page (size:=417) (bits:=0x8bac23e1f7123013a2cf26ba66d399a68b3c9ae06b999b4c1ae641ae6606b99013aa6a06ba69013aa6a06b89be6626f9987dc48c04e8b3c9ae9b1c9be649be59b4e9a689be668b3c9ae06b9b1c9be01b99806e649be6cb01b9901b999b2c06e6406e666c726f806e6601b9926f9b2c06e6406e666cb01b9901b999b4c1ae806e66806e61539906ba01b9854e66806e15399854e6606b89be01b9854e6601b9854e6626f806e15399854e6601b854e6615399013aaa7dce3c06e6406e64e3c06e6406e64013aa26f806e25f8db153991539915399897e36c54e6454e6454e6601b854e661539b3e666cf99023eaa4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c727 : K l638 l640 8388609 := page (size:=142) (bits:=0x8bac23e1f7123013958e2cf20f26b99999958e2cf20f26b99999dde6404ea6a404ea6a61f7123013958e2cf20f26b99999dde665638b3c83c9ae666677799013a9a81ae6404ea6a06b9908faa6a9) (by decide +kernel)
theorem c728 : K l638 l637 8388609 := B (p:=16777183) (by decide) c726 c727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c729 : K l605 l641 8388609 := page (size:=224) (bits:=0x1e19b2eb04387dc46c48c04e56399958e6404e9a404e9a446c04e9a404e9a61f7123958e669a6a6013a69866cbac10e1f711b123013a1fb2cf8df26b9964b3c9ae66687ecb3e37c9ae6664b3c9ae66404e87ee6687ee6404e8b3e668b3e6446c04e87ee6687ee6404ea6a61f7123a2cf26b999a9a9a87ee66013a9a9) (by decide +kernel)
theorem c730 : K l605 l637 8388609 := B (p:=16121887) (by decide) c728 c729
theorem c731 : K l605 l635 8388609 := B (p:=14598559) (by decide) c725 c730
theorem c732 : K l605 l633 8388609 := B (p:=12058531) (by decide) c724 c731
theorem c733 : K l605 l631 8388609 := B (p:=11960239) (by decide) c723 c732
theorem c734 : K l605 l629 8388609 := B (p:=10403839) (by decide) c722 c733
theorem c735 : K l605 l627 8388609 := B (p:=10076179) (by decide) c721 c734
theorem c736 : K l605 l627 4194305 := W (by decide +kernel) c735
theorem c737 : K l605 l625 4194305 := B (p:=5077759) (by decide) c720 c736
theorem c738 : K l605 l625 2097153 := W (by decide +kernel) c737
theorem c739 : K l605 l623 2097153 := B (p:=4194271) (by decide) c719 c738
theorem c740 : K l605 l621 2097153 := B (p:=2991103) (by decide) c718 c739
theorem c741 : K l605 l619 2097153 := B (p:=2990059) (by decide) c717 c740
theorem c742 : K l605 l617 2097153 := B (p:=2621119) (by decide) c716 c741
theorem c743 : K l605 l617 1048577 := W (by decide +kernel) c742
theorem c744 : K l605 l615 1048577 := B (p:=2031103) (by decide) c715 c743
theorem c745 : K l605 l613 1048577 := B (p:=1310719) (by decide) c714 c744
theorem c746 : K l605 l613 524289 := W (by decide +kernel) c745
theorem c747 : K l605 l611 524289 := B (p:=1048573) (by decide) c713 c746
theorem c748 : K l605 l609 524289 := B (p:=1048447) (by decide) c712 c747
theorem c749 : K l605 l607 524289 := B (p:=942079) (by decide) c711 c748
theorem c750 : K l605 l604 524289 := B (p:=912409) (by decide) c710 c749
theorem c751 : K l605 l604 262145 := W (by decide +kernel) c750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c752 : K l643 l642 524289 := page (size:=136) (bits:=0x37a003a9a98ec02e6402e66027800ea63b043804e87ee9a687ee06ba6981ae9a6aa806e6410e013a1fba64f806e15b02f999856c0be66601b856c0be66615b02f873c33e65833e66400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c753 : K l645 l644 524289 := page (size:=139) (bits:=0xde03b800e819e66819e00b99823c02e6402e66003a033810e66043804e66680ce00ba69802ea6a603b027800e819e043804e87ee6687ee09306b9906b999aa09399823e013aa806e6400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c754 : K l649 l646 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c755 : K l651 l650 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c756 : K l653 l652 2097153 := page (size:=37) (bits:=0xe81ee053804ea09399a824c1ae9a41ae9a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c757 : K l657 l654 8388609 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c758 : K l659 l658 16777217 := page (size:=464) (bits:=0x211ba1fb824e5cb26f0a7806e630f15b02f99915b02f99601b856c0be65856c0be66429e01b9856c0be66601b856c0be66615b02f9990a7806e69806e9a626f0a7806e30f09b15b02f99915b02f99909b15b02f99915b02f9998c3c26c56c0be66456c0be66426c56c0be66456c0be66601b826c56c0be66456c0be66609b15b02f99915b02f9990a7806e09b15b02f99915b02f999826c56c0be66456c0be66601b826c56c0be66456c0be66609b15b02f99b3c33e6433e66456c0be6cf0cf990cf999b3c33e6433e666093829e01b8c3e0cf99833e6630f833e9a60cfa69806e833e9a6833ea6a60a7806e30f09b833ea5c799a971e64799a60cfa971e647393a9a9393aa6a41f998e4ea9a907e6400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c759 : K l656 l660 16777217 := page (size:=23) (bits:=0x211ba1fb824e6609399aa9) (by decide +kernel)
theorem c760 : K l656 l658 16777217 := B (p:=33554167) (by decide) c758 c759
theorem c761 : K l656 l658 8388609 := W (by decide +kernel) c760
theorem c762 : K l656 l654 8388609 := B (p:=16121887) (by decide) c757 c761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c763 : K l655 l661 8388609 := page (size:=80) (bits:=0x67802e11ba1fb969846e87ee66a608f00baa6aa402eaa6aa26f0a7806e6601b990a7806e6601b99) (by decide +kernel)
theorem c764 : K l655 l654 8388609 := B (p:=10485751) (by decide) c762 c763
theorem c765 : K l655 l654 4194305 := W (by decide +kernel) c764
theorem c766 : K l655 l654 2097153 := W (by decide +kernel) c765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c767 : K l648 l662 2097153 := page (size:=105) (bits:=0xa07b05b067810e11b0139901399a608f804e6601399067a9823e9a905b067810e11b0139a404e669823e013a69804e9a419ea9823ea6a9) (by decide +kernel)
theorem c768 : K l648 l654 2097153 := B (p:=4194271) (by decide) c766 c767
theorem c769 : K l648 l652 2097153 := B (p:=2991103) (by decide) c756 c768
theorem c770 : K l648 l652 1048577 := W (by decide +kernel) c769
theorem c771 : K l648 l650 1048577 := B (p:=2096893) (by decide) c755 c770
theorem c772 : K l648 l646 1048577 := B (p:=2031103) (by decide) c754 c771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c773 : K l665 l663 1048577 := page (size:=381) (bits:=0x875c0ac00e831c76c16c0ce19b2eb043848c04e9a404e9a6123a69a9804e9a619b2eb043848c04e87ec9ae649ae6687ec9ae649ae6404e87ee6687ee66123a26b99a9a87ee66013a9a9033aa1fb99aa1fb8e6e6a799a6a416c0ce043804ea6a6a9810e013a8e6e9a6a39b06ba01b80be6602f99a01b80be6602f9b5cf7e64f7e666d73df993df9906ba01ba69b5cf7e65a01ba6d73df993df99a6d73df9b6e6664b6db996db993df9992db6e65b6e64016c0ce804e0fba6a60fba06b99a06b99a01383eea26f806e625f6c395806e69000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c774 : K l667 l666 2097153 := page (size:=170) (bits:=0x2b003a05b033886c10e01399a410e01399a621b043804e69a410e013a69a9033886e9a9886ea6a680ce21b00baa6a9afe6402eaa9221b00baa6bfa9fb01b9856c0be6501b9a7fc56c0be66456c0be666806e15b02f999856c0be6640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c775 : K l664 l668 2097153 := page (size:=311) (bits:=0x2b003a0c71db05b033866cbac10e666619b2eb0439999033a6905b033810e6604399033a6a416c0ce9a40ce9a9a0c71db033866c02e12399848e6402e9a619b00b848e661239900ba69033802e9a600ba6a40ce00ba69802e9a0fb99003a1db033814e01399804e66053804e69804e9a40ce053804e66013a69814e013a69804e9a6876c0ce05300ba90ce66a433a6900baaa4814c02ea433aa80dabc06e6901b9901b99a806e9a40) (by decide +kernel)
theorem c776 : K l664 l666 2097153 := B (p:=2990059) (by decide) c774 c775
theorem c777 : K l664 l666 1048577 := W (by decide +kernel) c776
theorem c778 : K l664 l663 1048577 := B (p:=2096893) (by decide) c773 c777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c779 : K l671 l669 2097153 := page (size:=259) (bits:=0xac00e816c19e21b043846c04e6404e669043846c04e6404e669886c23e01399804e6423e0139a6013a69067886e9a9886c23e9a908fa9a9a067886c02e11ba9a9846ea6bf09339b94e6e6424ce6e539b96a900b846ea09339b9939b99aa9846ea09339b972c29e01b99806e6429e660a7806e6601b9939b829e01b99806e660a7806e6601b99221b08f00baa6bfa6900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c780 : K l673 l672 2097153 := page (size:=297) (bits:=0xe0db876e053804e6601399814e01399804e9a61ef814e013a69804ea6a6053804ea9a81ae9a01b9920db876e05300ba90ce66a433824e660939900baa09399aa093957c29e51301b99651301b9901b99806e6655f0a7944c06e6406e6651301b9901b99806e6605300baa093a01ba3df22f9922f99a3df22f8b6e662db9922f992cb6e64b6e6664b2db992db99a01b826e3df22fa8d3a16399a35e163a69858e9a4000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c781 : K l670 l674 2097153 := page (size:=266) (bits:=0x3836e2570c71db05b36b067866cbac10e66662eb08f9908f99810e6419e9823e6416c19e04399823e6419e9823e6416e9a416e9a61ef05b810e013999a905b810e01399a6a60db895c31c76cdac19e19b00b846c48e66611b12399900ba69823c02e12399848e6402e12399848e6600ba69067802e11b99846e6608f00ba6900ba69802e9a600ba6987be00ba9a9802ea6a1fb99) (by decide +kernel)
theorem c782 : K l670 l672 2097153 := B (p:=2991103) (by decide) c780 c781
theorem c783 : K l670 l669 2097153 := B (p:=2990059) (by decide) c779 c782
theorem c784 : K l670 l669 1048577 := W (by decide +kernel) c783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c785 : K l647 l675 1048577 := page (size:=388) (bits:=0x875c0ac00e0db895c31c76c16cdac19e66419e6416c19e6419e6416e6416e661ef05b810e5905b810e669836e2570c71db36b067866c02e65823c02e6402e6600b99067802e6608f00b9900b99802e6600b9987be00b99802e6400e0db876e05399814e661ef814e6605399836e1db814c02e6402e6605300b9900b9a61ef814c02e9a402e9a605300ba6900ba6a40ac00e816c19e21b0439904399886c23e6423e6419e21b99886c23e6423e66819e21b00b9900b99886c23c02e6402e6423c02e6402e69003a886c14e6414e601399a886c14c02e9a900ba9a905300ba9a900ba9a9) (by decide +kernel)
theorem c786 : K l647 l669 1048577 := B (p:=2096893) (by decide) c784 c785
theorem c787 : K l647 l663 1048577 := B (p:=2031103) (by decide) c778 c786
theorem c788 : K l647 l646 1048577 := B (p:=1310719) (by decide) c772 c787
theorem c789 : K l647 l646 524289 := W (by decide +kernel) c788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c790 : K l677 l676 1048577 := page (size:=326) (bits:=0xee02b003a07b05b067990679905b0679906799a07b06799067802e6608f00b9900b99003a07b9814e6681ee05300b9900b99814c02e6402e6602b003a07b05b033810e6604399033a6905b033810e6604399033a69a07b033802e6600ba69033802e9a600ba69003a07b033814e601399814e01399804e640ce053804e6601399814e01399804e6681ec0ce05300ba6a402ea6a605300ba9a900ba9a9033814c02ea6a402ea6a9814c02ea9aa402ea9aa9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c791 : K l598 l678 1048577 := page (size:=377) (bits:=0xee1df1d702b003836e2570c71db05b36b067955587bc16e505b960db895c31c76cdac19e6506796587be6400e0db876e587be660db876e661ef9902b003a05b06795a06799003a9a902b003a05b0679906796819e6400ea6a61df1d702b003a0c71db05b033990339905b033990339905b0339903399a0c71db033990339903399003a1db0339903399a1db033990339902b003a05b0339903399a03399003a03399a033886c14c02e6402e6414c02e6402e6621b05300b9900b9905300b9900b9902b003a05b0339903399a0339802e6400e80ce605399a033814c02e6402e6605300b9900b99) (by decide +kernel)
theorem c792 : K l598 l676 1048577 := B (p:=1310719) (by decide) c790 c791
theorem c793 : K l598 l676 524289 := W (by decide +kernel) c792
theorem c794 : K l598 l646 524289 := B (p:=1048447) (by decide) c789 c793
theorem c795 : K l598 l644 524289 := B (p:=942079) (by decide) c753 c794
theorem c796 : K l598 l642 524289 := B (p:=912409) (by decide) c752 c795
theorem c797 : K l598 l642 262145 := W (by decide +kernel) c796
theorem c798 : K l598 l604 262145 := B (p:=524287) (by decide) c751 c797
theorem c799 : K l598 l604 131073 := W (by decide +kernel) c798
theorem c800 : K l598 l602 131073 := B (p:=262111) (by decide) c709 c799
theorem c801 : K l598 l600 131073 := B (p:=235519) (by decide) c708 c800
theorem c802 : K l598 l596 131073 := B (p:=163819) (by decide) c707 c801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c803 : K l681 l679 262145 := page (size:=115) (bits:=0x3e80ee0af003a067810e01399a608f804e6601399a067802ea6a9823c02ea9aa829e6402eaa9000e819e043804ea6a09306b9906b99aa0939900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c804 : K l684 l682 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c805 : K l687 l685 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c806 : K l689 l688 2097153 := page (size:=452) (bits:=0x280cc01e00b807e994e11782b999845e66994ea01b980be66a01b80be6602f99807e994e11782b829e2ef56b01b8c3c0be640be6630f02f9902f9901b80be6602f9901b8c3c0be640be6630f02f9902f998bbd5ac06e02f9980be17f9985fe6406e02f9980be9a406e02f9980be9a60a7806e30f02f8a7e66902fa698c3c0be29f99a40be9a601b80be9a602fa9a9829e01b8c3e9a630fa9a9806ea9aa9845e0a78bbc06e02f8f8c5fca7e9a4a7e9a698f8c5fe9a6980be3e317f29fa6929fa9a9a98f8c5fea6a6a406e02f8a7ea6a6a980be29faa6aa6aaa98bbc06e02f85fea6a617faa6aa602f85feaa4000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c807 : K l686 l690 2097153 := page (size:=163) (bits:=0x2816c0cc01e043807c04e69013a69807e69810e01f013a69013a69807e9a401e043807c04e9a404e9a601fa69810e01f013a69013a65396994e6601fa6994e640cc01e807e9a6807e9a9007a01fa6a6807ea6a9) (by decide +kernel)
theorem c808 : K l686 l688 2097153 := B (p:=4194271) (by decide) c806 c807
theorem c809 : K l686 l685 2097153 := B (p:=2991103) (by decide) c805 c808
theorem c810 : K l686 l685 1048577 := W (by decide +kernel) c809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c811 : K l683 l691 1048577 := page (size:=411) (bits:=0x80ac00e816c19c01e04399810e6401e08f99823e6419c01e9a401e08f99823e66819c01e00b837c07c46e511b95837c07c46e511b96600b837c07c46e511b9660df01f11b9911b999007823c02e01f99807e6402e01f99807e6608f00b807e6601f9900b807e6601f99003a007814e0df01f013990139901399837c07c04e6404e6404e66053837c07c04e6404e6404e660df01f013990139901399a007814c02e0df01fa69842e660df01fa69842e6402e0df01fa69842e660df01fa6a610ba69814c02e0df01fa6a610b9a60df01fa9a9842e9a402e0df01fa9a9842e9a9837c07ea6a09399842ea6a0a799) (by decide +kernel)
theorem c812 : K l683 l685 1048577 := B (p:=2031103) (by decide) c810 c811
theorem c813 : K l683 l685 524289 := W (by decide +kernel) c812
theorem c814 : K l683 l682 524289 := B (p:=1048573) (by decide) c804 c813
theorem c815 : K l683 l682 262145 := W (by decide +kernel) c814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c816 : K l680 l692 262145 := page (size:=39) (bits:=0x280ee02b003a69003a6980ac00e9a400e9a03399) (by decide +kernel)
theorem c817 : K l680 l682 262145 := B (p:=524287) (by decide) c815 c816
theorem c818 : K l680 l679 262145 := B (p:=429823) (by decide) c803 c817
theorem c819 : K l680 l679 131073 := W (by decide +kernel) c818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c820 : K l695 l693 131073 := page (size:=126) (bits:=0x817c03e80ee003a067810e6608f99a067802e60df01f99608f00b807e6601f9900b807e6601f99800e80ce043807c04e9a404e9a601fa69810e01f013a69013a69807e9a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c821 : K l700 l696 1048577 := page (size:=62) (bits:=0x9e003a033810e01f013a69013a69807e9a6043807c04e9a404e9a9807e9a90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c822 : K l702 l701 1048577 := page (size:=436) (bits:=0x800e819e043837c07c04e1b7961b79404e9a404e10b99842e660df01fa69842e6608f807c04e9a404e9a601f013a69013a6a6819e00b837c07e1b7a11709339b8c8e0c301b80be5733a38b6e662db993a3a6995cce8e2db998b6e64e8e9a602f95cce8e2db998b6e64e8e9a65733a38b6e998b6e9a4e8ea6a406e02f95cce8e2db998b6e64e8e9a65733a38b6e662dba64e8e9a980be5733a38b6e9a62dba693a3a9a995cce8e2dba698b6e9b7e669b7e64e8ea9a9b7e6601b80be3a38b6ea16399a858e662dba6df858e787999e1e661639e1e6678799a6df858ea9aa6163aa9aaa81ea0ba69a900000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c823 : K l699 l703 1048577 := page (size:=68) (bits:=0x2003a067810e6608f99a067802e0df01f999837c07e66608f00b807e6601f9900b807e6601f99) (by decide +kernel)
theorem c824 : K l699 l701 1048577 := B (p:=2096893) (by decide) c822 c823
theorem c825 : K l699 l696 1048577 := B (p:=2031103) (by decide) c821 c824
theorem c826 : K l699 l696 524289 := W (by decide +kernel) c825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c827 : K l698 l704 524289 := page (size:=227) (bits:=0x203b027800e819c01e6401e66819c01e6401e66003a0670079900799a067007802e6600b99007823c02e6402e6608f00b9900b99027800e80cc01e6401e60439680cc01e00b99802e6401e00b99802e66003a033007810e6604399007810e6604399a033007802e01f99807e6600b807e6601f99007802e01f99807e6600b807e6601f99) (by decide +kernel)
theorem c828 : K l698 l696 524289 := B (p:=1048573) (by decide) c826 c827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c829 : K l697 l705 524289 := page (size:=81) (bits:=0x1780ee003a69800e80cc01e6401e6680cc01e6401e6603b800e819e66819e66003a03399a033802e6600b99) (by decide +kernel)
theorem c830 : K l697 l696 524289 := B (p:=1048447) (by decide) c828 c829
theorem c831 : K l697 l696 262145 := W (by decide +kernel) c830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c832 : K l694 l706 262145 := page (size:=53) (bits:=0x80de03b800e660039a603b027800e9a6003a69027800e9a6003a69) (by decide +kernel)
theorem c833 : K l694 l696 262145 := B (p:=524287) (by decide) c831 c832
theorem c834 : K l694 l696 131073 := W (by decide +kernel) c833
theorem c835 : K l694 l693 131073 := B (p:=262111) (by decide) c820 c834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c836 : K l710 l707 262145 := page (size:=455) (bits:=0xfa07703b82bc00e0db8c7c95c31c19e04399823e669a419e04399823e661ef810e6604399836e31f2570c7067802e69823c02e6900ba69802e9a600b99067802e9a608f00ba6900ba6987be00ba69802ea6a400e0db895c31c19e043804e669823e01399804e66804e66804e661ef810e01399a6043804e9a6a60db895c31c19e00ba9a9823c02ea6a402ea6a9802e83ee9a683ee9a600ba9aa61ef802eaa896c06e02fa6980be9a901ba9aa420af003a31f0c7033810e013a69a9810e013a69a9033a01383ee660fb99a01383ee9a60fba681ae640ce043804e9a6a6043804ea6a5cf06b9906b99aa5cf9900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c837 : K l713 l711 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c838 : K l715 l714 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c839 : K l717 l716 1048577 := page (size:=346) (bits:=0x20af003a31f0c703300788ac10e013a69a9043804e9a6a622b043804e9a6a410e013a6a6a900788ac10e013a69a9043804e9a9aa622b043804ea6a6a9043804ea6a06b99aa9033007a01383ee660fb9a6804e0fba6983ee9a06b99007a01383ee9a60fba681ae66804e0fbaa6a806e36f998dbe660fba06ba01ba6a6806ea6a900cc01e043804e9a9aa6043804ea6a5cf06b9906b99aa5cf99007810e013a973e66a5cf06b9906b99aa5cf9a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c840 : K l720 l718 2097153 := page (size:=409) (bits:=0x20db895c31c19c01e22b00ba9a900ba9a988ac02ea6a900baa6a900788ac23c02ea6a20f9900ba883e66a20f9908f00baa6a900baa6aa622b08f00baa6aa402eaa6aa55f0a799908f00baa9aa829e01ba4aba9aa84e6692aeaa83ea6a90001e00ba0fba69a0fba69802e83ee824e66824e6683ee824e0a7806e6601b99829e01b99806e66824e0a7806e36fa6a636fa9a9806e36fa9aa636faa6aa60a7806e36f09baaa40001e00baa6a9802eaa6aa0a7806e6601b9987bc01e00baaa01b80be9a602fa6a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c841 : K l719 l721 2097153 := page (size:=199) (bits:=0x836e2570c706700788ac10e01399a410e01399a622b043804e669043804e66900788ac23e01399804e6423e01399804e6622b08f804e660139908f804e6601399007a01399a01399007a01399a0139987bc01e043804e69a6043804e9a6a401e043804e9a6a6043804ea6a6a9) (by decide +kernel)
theorem c842 : K l719 l718 2097153 := B (p:=4194271) (by decide) c840 c841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c843 : K l712 l722 2097153 := page (size:=375) (bits:=0xe0db8c7c95c31c19c01e22b043990439988ac10e6410e6401e22b08f9908f9988ac23e6423e6401e9a401e9a419c01e04399810e6401e08f99823e661ef007810e66043804e66401e043804e669810e01399a60db8c7c95c31c19c01e22b00ba6900ba6988ac02e9a402e9a401e22b08f00ba6900ba6908f00ba6900ba6988ac23c02e9a402e9a423c02e9a402e9a401e00ba69802e9a401e00ba69802e9a419c01e00ba69802e9a401e08f00ba6900ba69823c02e9a402e9a987bc01e00ba69802ea6a401e00ba9a9802ea6a9) (by decide +kernel)
theorem c844 : K l712 l718 2097153 := B (p:=3438583) (by decide) c842 c843
theorem c845 : K l712 l718 1048577 := W (by decide +kernel) c844
theorem c846 : K l712 l716 1048577 := B (p:=2031103) (by decide) c839 c845
theorem c847 : K l712 l714 1048577 := B (p:=1310719) (by decide) c838 c846
theorem c848 : K l712 l714 524289 := W (by decide +kernel) c847
theorem c849 : K l712 l711 524289 := B (p:=1048573) (by decide) c837 c848
theorem c850 : K l712 l711 262145 := W (by decide +kernel) c849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c851 : K l709 l723 262145 := page (size:=202) (bits:=0xa07703b82bc00e0db99836e6400e0db99836e660af003a68c7c31c0ce65400e831c0ce65a0c7033990339903b82bc00e81ec19e50679681ec19e6419e6400e81ec19e6419e6681ec19e6419e660af003a07b0339903399a07b0339903399003a07b033990339810e5a07b033802e6600b99033802e6600b99) (by decide +kernel)
theorem c852 : K l709 l711 262145 := B (p:=524287) (by decide) c850 c851
theorem c853 : K l709 l707 262145 := B (p:=524221) (by decide) c836 c852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c854 : K l727 l724 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c855 : K l729 l728 524289 := page (size:=416) (bits:=0x17a003a00798ec10e01f013a0ce845e66a6833a11706b9906b99a06b99013aa9a81ae896c06e6406e66896c06e6406e6601fa0cea9aa4043807c04ea117993e6664f99a845c1ae64f8bbc96c06e02f85fe6617f9980be17f9985fe9a406e85fe6685fe9a496c06e02fa6a602fa9a901baa6a98bbc96c06e02f85fe9a617fa6980be17fa6a617fa9a901ba17fa69a17fa9a925b01b80bea9aa602faa9aaa4a79901baaa4993e2ef25b01b80be17fa78b99a78b9985fea6a980be17fa78ba69a78ba9a929e6617faa929e6401ba17faa6aa40000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c856 : K l731 l730 524289 := page (size:=466) (bits:=0x1780ee003a067007810e0df01f01386de9a61b7a69013a824e66a09306b9906b99013842ea6a610ba06b99a06b9a60df01fa824e66a0939a610ba9aa6043837c07c04e1b7a117093943e669093943e669aa61b7a11709306ba25b01b9901b99a25b01b9901b9906ba25b01b9901b99a25b01b9e3c26c0be640be659e3c26c0be640be6426c0be640be6406e678f09b9909b9909306ba01b9a6806e9a41ae806e09b99826e66806e09b99826e69004ea093943e25b01b80be1cfa9a9aa2979980be1cfa8a5e929e66929e66aa4a7aa38e9a6a8e3a8e799a8e799006eaa297a6a400001e08f807c04eaa6a06ba2ef01b9901b99a2ef01b99e3e6406e69000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c857 : K l734 l732 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c858 : K l736 l735 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c859 : K l738 l737 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c860 : K l740 l739 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c861 : K l742 l741 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c862 : K l744 l743 4194305 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c863 : K l746 l745 8388609 := page (size:=78) (bits:=0x5ba01f083013a9a9013a9a9083013a9a81ae6404ea9a81ae66807ea8c8e0c301b9901b99806e64) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c864 : K l749 l747 8388609 := page (size:=244) (bits:=0xa0df01f83ee824e323998c8ea170c301b9901b990c301b9901b99806e66824e323830c06e36fa698dbe9a406e36fa698dbe9a9806e36fa9a98dbea6a98c8e0c301b8dbc26ea6a909baa6a98dbc26ea9aa909baa9aaa4a796fd74e6574e665bf5d3995d39901b8dbc26ea9aa909baa9aaa4a79974e6636f09baaa400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c865 : K l748 l750 8388609 := page (size:=294) (bits:=0xa0df01f08301383ecc0e9a4c0e9a60fb303a69303a6901383ee9a60fba6824c1ae641ae6420c04e0fba6824e660fba09306b9906b99a09306b9906b9901383ee824e66824e660fba09306b9906b99a09306ba6906ba69083013842c3ee9a90fba9a9842c3ee81ae6681ae643ee81ae6681ae69013842c3eea6a43eea6a9842c3ee81ae6681ae9a43ee81ae9a681ae830c06e6406e66830c06e6406e636f99) (by decide +kernel)
theorem c866 : K l748 l747 8388609 := B (p:=12058531) (by decide) c864 c865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c867 : K l752 l751 8388609 := page (size:=187) (bits:=0x67a0df01f86dc47e98b2e6447e98b2e6611fa62cb99842c47e98b2e6447e98b2e6608f807e11fa407998b2e9a611fa98fe662cba806e66a01ba69807e11fa4078c8e6698b2ea01b854e6615399a806e153aa3ae9a86e66a8eba929e5d399974e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c868 : K l754 l753 8388609 := page (size:=31) (bits:=0x810e01f013a6a404ea6a601fa9a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c869 : K l756 l755 8388609 := page (size:=326) (bits:=0x22eb08f807c20c48c04e11f89ae59847e26b998b2e6404ea6a404e11fa62cb99847e98b2e6420c48c04e11f89ae662cb99847e26b998b2e6404ea6a404e11fa62cb99847e98b2e6601f083123013847e26b998b2e6611f89ae662cb99013a9a9013847e98b2e6611fa62cb981ae6420c48c04e11f89ae662cb9a611f89ae06b999b4c1ae641ae662cb81ae6606b99013aa6a06b99013847ea62cba69847e81ae662cb81ae6981ae9a423e01fa9a9807ea6a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c870 : K l733 l757 8388609 := page (size:=339) (bits:=0x219b2eb043837c07c46c20c48c04e1b711f303993039911f9986dc47cc0e64c0e6447e6404e1b79986de6404e1b711f9911f9986dc47e6447e6404e11f99847e6446c20c48c04e11f99847e6404e9a404e11f99847e99013847e6611f99083123013842c47e6447e6610b11f9911f99013842e6610b99013842c47e6447e6610b11f9911fa660df01f083123847cc0e64c0e669847e6420c48e11f99a611fa6420c48e10b11f9911f99842e6610b11f9911fa660df01f86de669842e660df01f013a69013a69013842e6610b99) (by decide +kernel)
theorem c871 : K l733 l755 8388609 := B (p:=16121887) (by decide) c869 c870
theorem c872 : K l733 l753 8388609 := B (p:=14598559) (by decide) c868 c871
theorem c873 : K l733 l751 8388609 := B (p:=12058531) (by decide) c867 c872
theorem c874 : K l733 l747 8388609 := B (p:=10403839) (by decide) c866 c873
theorem c875 : K l733 l745 8388609 := B (p:=10076179) (by decide) c863 c874
theorem c876 : K l733 l745 4194305 := W (by decide +kernel) c875
theorem c877 : K l733 l743 4194305 := B (p:=5077759) (by decide) c862 c876
theorem c878 : K l733 l743 2097153 := W (by decide +kernel) c877
theorem c879 : K l733 l741 2097153 := B (p:=4194271) (by decide) c861 c878
theorem c880 : K l733 l739 2097153 := B (p:=2991103) (by decide) c860 c879
theorem c881 : K l733 l739 1048577 := W (by decide +kernel) c880
theorem c882 : K l733 l737 1048577 := B (p:=2031103) (by decide) c859 c881
theorem c883 : K l733 l735 1048577 := B (p:=1310719) (by decide) c858 c882
theorem c884 : K l733 l732 1048577 := B (p:=1074559) (by decide) c857 c883
theorem c885 : K l733 l732 524289 := W (by decide +kernel) c884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c886 : K l759 l758 1048577 := page (size:=175) (bits:=0xee1b3003a067007810e403013a69013a69900e9a6043900c04e9a404e9a9900e9a9007823e403013a69013a69900c04e9a404ea6a608f900c04e96ce6696ce6404ea6a06b99900c04e96ce6696ce06b9981ae6404ea9a81ae9a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c887 : K l762 l760 1048577 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c888 : K l764 l763 2097153 := page (size:=318) (bits:=0x3a07b007814e0df01f013a8b5c24e6424e66a2d709306b9906b9a424c1ae641ae643799013a824e50f99a6a09306ba01b986be66806e1af9986be641ae806e1af09b9909b9986bc26e6426e66806e1af09b9909b9986bc26e6426e622f99013842ea9aa01b99842e81ae806e61af99a01b86be661af9920df01f013a824e50f8bbc06e61af9901b986be662ef01b986be6406e61af99a2ef01b86bc26e6426e661af09b9909b9901b86bc26e6426e661af09b9909b99000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c889 : K l767 l765 8388609 := page (size:=475) (bits:=0x19c01e00b837c07c46c20e1b7303a1170939909399a9a986de845c24e9a424e9a6a9aa911b083a824e5cb99a6a093a01b80be6980be9a6806e09b02fa6a40bea6a609b02fa9a902fa9a9aa806ea6a420e10baa6a896c06e6406e6610baa01b80be9a602fa6920df01f11b08386dcc0e845c24e5cb0a7990a799829e62ef56b25b01b995424e0a799829e01b99806e66a0a7896c06e6406e6625b01b9901b99a829e01b98c3e6601ba6986de845c24e0a78bbc06e02f8f8c5fca7ea6a929faa6a9aa63e317faa6a991d45e9a545e9a6a991d45e793999e4e6545e793999e4e6602f8f8c5fca7ea991e87d45e9a5bf99517a9a9517a5bf99a5bf990000000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c890 : K l769 l768 8388609 := page (size:=477) (bits:=0x1e08f00b807c20ea6a420ea9aa601f083aa6a9083aa0a799aa0a7806e61af99806e1af9986be6402e01f083aa6a9083aa9aa806e1af153991539986bc54e6454e6601f083aa0a799aa0a78bbc06e1af1538f8c5fe6663e317f9991538f8c5fe6663e317f99986bc54e3e317f9998f8c5fe66454e3e317fa69a63e317fa69a406e1af153a69153a6a61af153a9a9153a9a98bbc06e1af15385fe6617fa6915385fe9a617fa6986bc54e17fa6985fe9a454e17fa6a617fa9a901b86bc54ea6a454ea9aa61af153aa6aa454eaa6aaa23517a9aa545e8efa9a9a3bea6a9208f00b807c20eaa6aa01b86be64ab9986be4ab9992ae640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c891 : K l771 l770 8388609 := page (size:=374) (bits:=0x200b837c07c46c20e1b7303a69a61b7a1170939969a911b083a824e66a09399aa420e10ba9a9842ea6a9837c07c46c20e1b7303a1170939909399a9a986de845c24e6424e66a0a799aa446c20ea093972c29e6429e660a799a824e0a7806e6601b986bc0be640be660a7806e1af09b02f9902f9909b02f9902f9986bc26c0be640be6426c0be640be6601b86bc26c0be640be6426c0be640be661af09b02f9902f9909b02f9902f99aa0a7806e6601b986be6420e10ba829e66a0a7896c06e65896c06e65842ea0a7806e6601b986bc0be640be64) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c892 : K l766 l772 8388609 := page (size:=119) (bits:=0x802e0df01f11b08386dcc0e99986de99a446c20ea6a6a420e10ba69842e9a60df01f11b08386dcc0e9a6986de9a6a446c20ea6a6a420e10ba69842e9a9) (by decide +kernel)
theorem c893 : K l766 l770 8388609 := B (p:=16777183) (by decide) c891 c892
theorem c894 : K l766 l768 8388609 := B (p:=16121887) (by decide) c890 c893
theorem c895 : K l766 l765 8388609 := B (p:=10485751) (by decide) c889 c894
theorem c896 : K l766 l765 4194305 := W (by decide +kernel) c895
theorem c897 : K l766 l765 2097153 := W (by decide +kernel) c896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c898 : K l774 l773 8388609 := page (size:=471) (bits:=0x16c19c01e043837c07c46c20c04e1b73039586dcc0e5404e61b79404e6446c20c04e9a404e9a404e69083013842e6610b990139842e660df01f0838c0e59083a69083842e666043837c07c46c20c04e1b730399986dcc0e66404e1b79986de6404e9a446c20c04e9a404e9a404e9a420c04e10b99842e6404e10b99842e660df01f0838c0e669083a69083842e6610b99007823e01f083013a69013a69083013a69013a69807c20c04e9a404e9a420c04e9a404e9a608f807c20c04e9a404e9a420c04e9a9013a6a601f083013a6a404ea6a420c04ea6a404ea6a419c01e837c07e1b799a610b99a0df01f86de66a610b9a401e08f807e9a9807ea6a608f807ea6a9807ea9aa9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c899 : K l761 l775 8388609 := page (size:=326) (bits:=0x16c19c01e043837c07c46c20c04e6404e6404e6446c20c04e6404e6404e6420c04e6404e660df01f083990839908399810e0df01f11b08301399013990139911b0830139a404e69013990830139901399837c07c20e6420e6420e6401e08f807c20c04e6404e6420c04e6404e6601f0830139901399083013a690139a608f807c20c04e9a404e69083013a69013a69807c20c04e9a404e9a420c04e9a404e9a419c01e837c07e666837c07e1b7969842e6401e08f807e69807e9a608f807e9a601fa69) (by decide +kernel)
theorem c900 : K l761 l773 8388609 := B (p:=10485751) (by decide) c898 c899
theorem c901 : K l761 l773 4194305 := W (by decide +kernel) c900
theorem c902 : K l761 l773 2097153 := W (by decide +kernel) c901
theorem c903 : K l761 l765 2097153 := B (p:=4194271) (by decide) c897 c902
theorem c904 : K l761 l763 2097153 := B (p:=2991103) (by decide) c888 c903
theorem c905 : K l761 l763 1048577 := W (by decide +kernel) c904
theorem c906 : K l761 l760 1048577 := B (p:=2031103) (by decide) c887 c905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c907 : K l778 l776 2097153 := page (size:=466) (bits:=0x3a033007814e01f0139901399807c04e69013a69814e01f013a69013a69807c04e9a404e9a401e053807c04e9a404e9a601f013a69013a69814e01f013a69013a69807c04e9a404ea6a680cc01e05300b807e883d0ce666883d0ce9a69807e883d0ce4072d7999a62d799a20f433a55f63f0a7990a7999a0a799a0a79900b807e883e40799a6883e98fe51301b9901b99806e66a01b9a601fa20f901e55f0a78bbd44c06e6406e6544c06e6406e662ef51301b9901b9951301b9901b998bbc06e6406e660a7806e69806e69a0a7806e9a601ba6a4814c02e01fa433901cb5e990de669a90001e05300b807e883d0ce4072d7a643799a6a62d7a6437806e6601b9900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c908 : K l780 l779 2097153 := page (size:=428) (bits:=0xa0c7033007866c02e01f083123999083123999807c20c48e66420c48e66402e01f99807e6619b00b807c20c48e66420c48e66601f08312399908312399900b807e6601f99007866c02e01f083123999083123999807c20c48e66420c48e66402e01f99807e6619b00b807c20c48e999083123a69a601f083123a69a420c48e9a6900b807e69807e9a40cc01e00b807c20e6420e6601f0839908383ee66600b807c20e0fb99908383ee660fb99807c20e0fb9983ee6420e0fb9983ee6401e00b807c20e0fb99908383ee660fb99807c20e0fb9983ee6420e0fb9983ee6600b807c20e0fb9983ee6420e0fb9983ee6601f08383ee660fb9908383ee6983ee69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c909 : K l777 l781 2097153 := page (size:=271) (bits:=0xa0c705b033007866cbac10e666619b2eb043807c20c48c04e65420c48c04e65666401e19b2eb043807c20c48c04e65420c48c04e65666619b2eb043807c20c48c04e6404e6404e6420c48c04e6404e6404e6601f0831239508312399999033007a6807e6401e807e66807e6416c0cc01e9a01f08301399420c04e6404e6401e807c20c04e650830139901399a01f08301399013990830139901399033007a01f99a01f99007a01f99a01f99) (by decide +kernel)
theorem c910 : K l777 l779 2097153 := B (p:=4194271) (by decide) c908 c909
theorem c911 : K l777 l776 2097153 := B (p:=2991103) (by decide) c907 c910
theorem c912 : K l777 l776 1048577 := W (by decide +kernel) c911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c913 : K l783 l782 2097153 := page (size:=273) (bits:=0xe0db801e05399814e661ef007814e6605399007814e601f0139901399814e01f0139901399807c04e6404e660db801e05300b9900b837c07e65837c07e66605300b837c07e65837c07e66402e0df01f999837c07e6661ef007814c02e01f99807e6402e01f99807e6605300b807e6601f9900b807e6601f9a401e05300b807e6601f9a402e01fa69807e9a605300b807e9a601fa6900b807e9a601fa69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c914 : K l726 l784 2097153 := page (size:=263) (bits:=0x3836e2570c705b36b067007866cbac10e55866cbac10e65401e62eb08f99401e6419c01e9a401e608f9905b007a690079a416c01e6401e661ef05b007810e6604399007a6905b007810e6604399007a69836e2570c736b067007866c02e6402e6619b00b9900b99007823c02e6402e6608f00b9900b99007802e6600b99007802e6600b99007802e6600b9987bc01e00b99802e6401e00b99802e601f0839420e5) (by decide +kernel)
theorem c915 : K l726 l782 2097153 := B (p:=2991103) (by decide) c913 c914
theorem c916 : K l726 l782 1048577 := W (by decide +kernel) c915
theorem c917 : K l726 l776 1048577 := B (p:=2031103) (by decide) c912 c916
theorem c918 : K l726 l760 1048577 := B (p:=1310719) (by decide) c906 c917
theorem c919 : K l726 l758 1048577 := B (p:=1074559) (by decide) c886 c918
theorem c920 : K l726 l758 524289 := W (by decide +kernel) c919
theorem c921 : K l726 l732 524289 := B (p:=1048573) (by decide) c885 c920
theorem c922 : K l726 l730 524289 := B (p:=942079) (by decide) c856 c921
theorem c923 : K l726 l728 524289 := B (p:=912409) (by decide) c855 c922
theorem c924 : K l726 l724 524289 := B (p:=741679) (by decide) c854 c923
theorem c925 : K l726 l724 262145 := W (by decide +kernel) c924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c926 : K l725 l785 262145 := page (size:=453) (bits:=0x894caac4ae17307703b80ac00e0db99836e6400e0db99836e6602b003a69003a6903b80ac00e9a07b0679419e6400e9a07b9980ac00e81ec16c0ce640ce6416c0ce640ce6681ec0ce640ce6400e81ec0ce640ce6681ec0ce640ce640ee1b3003a69003874e0679606799874e06799819e661b3003a03399a03399003874e0339980ce661d380ce66033802e6600b9980ee003a6819e5800e80ce6680ce66800e9a616f03b800e9a9800e816c0ce640ce6680ce640ee14f003a05b99a802e6400e816e9a6a00b99853c00e816c0ce9a40ce9a680ce00b820e6608399802e08399820e6400e816c0ce820c04e9a404e69a083013a69013a69033aa6aa4) (by decide +kernel)
theorem c927 : K l725 l724 262145 := B (p:=524287) (by decide) c925 c926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c928 : K l788 l786 524289 := page (size:=396) (bits:=0x5e16f03b800e816c01e6401e66801e66003a05b03300799007990330079900799a0330079802e6401e00b99802e640ee14f003a05b0079900799a007802e6600b99003a05b007a69007a69a007802e9a600ba69853c00e816c0cc01e9a401e9a01399033007a6a401ea6a680cc01e00ba69802e9a9007802e9a9802ea6a400e816c0cc01e804e9a6804e9a401e804e9a6804ea6a40cc01ea9aa9007aa9085bc0ee003a05ba69a802e66003a05b033a01399a013a69033aa6a9a033802eaa89e9a8ae6400ee14f003a05ba013a9a900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c929 : K l790 l789 524289 := page (size:=35) (bits:=0x17a003a6801e66800ea6a63b00b9900b99) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c930 : K l792 l791 524289 := page (size:=157) (bits:=0x1780ee003a067007996819c01e6401e66003a0330079900799a033007990079980ee003a067810e59a067802e6608f00b9900b99800e80ce04399810e01f0139901399807e6680ce00b807e6601f9a600b807e9a601fa69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c931 : K l795 l793 1048577 := page (size:=227) (bits:=0x3b86cc00e819e66819e00b999003874e067810e6608f99819e043804e66608f804e6601399874e067802e9a608f00ba6900ba69819e00ba9a9823c02ea6a402ea6a61b3003a033810e6604399a033802e40399900e6600b900e6640399003874e033810e013928e664a399a4a399810e013928e664a399a4a3990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c932 : K l798 l796 1048577 := page (size:=384) (bits:=0x202b003a07b05b033810e6604399033a6905b033810e6604399033a69a07b033802e601f99802e01f99807e640ce00b807e6601f99802e01f99807e6400e81ec0ce053807c04e6404e6601f0139901399814e01f0139901399807c04e6404e640ce053807c04e6404e6601f0139901399814e01f0139901399807c04e6404e6681ec0ce05300b807e69807e9a402e01fa69807e9a605300b807e9a601fa6900b807e9a601fa6a40ce05300b807e9a601fa6a402e01fa6a601fa9a9814c02e01fa9a9807ea6a900b807ea6a9807ea9aa0a799) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c933 : K l797 l799 1048577 := page (size:=112) (bits:=0x202b003a07b05b067990679905b0679906799a07b067802e6608f00b9900b99067802e6608f00b9900b99003a07b814e6605399a07b814c02e6402e6605300b9900b99) (by decide +kernel)
theorem c934 : K l797 l796 1048577 := B (p:=2031103) (by decide) c932 c933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c935 : K l794 l800 1048577 := page (size:=174) (bits:=0xee02b003836e2570c705b36b06799419e505b9587bc16e6416e660db895c31cdac19e666661ef99003836e987be660dba61ef9980ac00e831c16c0ce640ce6416c0ce640ce66831c0ce640ce6400e80ce6680ce22b05300b9900b99622b05300b9900b9905300b9900b99) (by decide +kernel)
theorem c936 : K l794 l796 1048577 := B (p:=1310719) (by decide) c934 c935
theorem c937 : K l794 l793 1048577 := B (p:=1074559) (by decide) c931 c936
theorem c938 : K l794 l793 524289 := W (by decide +kernel) c937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c939 : K l802 l801 1048577 := page (size:=196) (bits:=0xee1b3003a6819c01e65003874e0670079900799819c01e6401e661d3819c01e6401e66067007990079986cc00e80cc01e6401e6680cc01e6401e6400e1d380cc01e6401e66033007810e5810e5007810e5810e661d380cc01e00b99802e6401e00b99802e66033007802e6600b99007802e6600b99) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c940 : K l787 l803 1048577 := page (size:=313) (bits:=0x1dc0ee02b003836e660db99003836e660db9980ac00e9a0c70330079900799400e9a033007990079903b80ac00e81ec16c19c01e65416c19c01e6401e6419c01e65a07b06700799007990670079900799003a07b0079900799a07b007990079980ac00e81ec16c0cc01e6401e640cc01e6401e6416c0cc01e6401e640cc01e6401e6681ec0cc01e6401e640cc01e6401e6400e81ec0cc01e6401e640cc01e6401e6681ec0cc01e6401e640cc01e605300b9900b99007814c02e6402e6605300b9900b99) (by decide +kernel)
theorem c941 : K l787 l801 1048577 := B (p:=1074559) (by decide) c939 c940
theorem c942 : K l787 l801 524289 := W (by decide +kernel) c941
theorem c943 : K l787 l793 524289 := B (p:=1048573) (by decide) c938 c942
theorem c944 : K l787 l791 524289 := B (p:=942079) (by decide) c930 c943
theorem c945 : K l787 l789 524289 := B (p:=912409) (by decide) c929 c944
theorem c946 : K l787 l786 524289 := B (p:=741679) (by decide) c928 c945
theorem c947 : K l787 l786 262145 := W (by decide +kernel) c946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c948 : K l708 l804 262145 := page (size:=177) (bits:=0x22532ab12b85cc1dc0ee02b003990039980ac00e690039903b80ac00e9a400e6980ac00e9a400e9a40ee1b3003990039874e661b30039a400e1d399874e6603b800e69800e9a6800e6616f03b800e66003a6903b853c00e9a400e9a614f003a69003a69) (by decide +kernel)
theorem c949 : K l708 l786 262145 := B (p:=524287) (by decide) c947 c948
theorem c950 : K l708 l724 262145 := B (p:=524221) (by decide) c927 c949
theorem c951 : K l708 l707 262145 := B (p:=429823) (by decide) c853 c950
theorem c952 : K l708 l707 131073 := W (by decide +kernel) c951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c953 : K l810 l805 1048577 := page (size:=386) (bits:=0xec09e0af003a07b0679906799a07b0679906799003a07b0679906799a07b067990679982bc00e81ec19e6419e6681ec19e6419e00b999003a07b06799067810e5823e6681ec19e00b99823c02e6402e6419e00b99823c02e6402e6409e0af003a07b0339903399a07b03399033802e6600b99003a07b0339810e5033810e5810e6681ec0ce00b99802e640ce00b99802e660af003a07b033810e6604399033810e6604399a07b033802e6600b99033802e6600ba69003a07b033810e6604399033810e013999810e01399a681ec0ce00ba69802e9a40ce00ba6a600ba9a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c954 : K l809 l811 1048577 := page (size:=239) (bits:=0xec09e0af003836e660db99003836e660db895c31c19e55982bc00e0db99836e31f2570c7067999419e587be6400e0db895c31c19e66587be660db895c31c19e66661ef9902782bc00e8c7c31c0ce6568c7c31c0ce640ce640ce6400e831c0ce640ce66831c0ce640ce660af003a31f0c7033990339903399a31f0c7033990339903399003a0c70339903399a0c70339903399) (by decide +kernel)
theorem c955 : K l809 l805 1048577 := B (p:=1310719) (by decide) c953 c954
theorem c956 : K l809 l805 524289 := W (by decide +kernel) c955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c957 : K l808 l812 524289 := page (size:=380) (bits:=0x81dc0ec09e0af003836e660db99003836e660db9982bc00e0db99836e6400e0db99836e6409e0af003a69003a6982bc00e9a400e9a0c7033007990079940ec09e0af003a69003a6982bc00e9a07b06700799419c01e65003a07b06700799419c01e6401e6681ec19c01e6401e6419c01e6401e6409e0af003a681ec0cc01e6401e640cc01e6401e6400e81ec0cc01e6401e640cc01e6401e6681ec0cc01e6401e640cc01e6401e660af003a07b03300799007990330079900799a07b03300799007990330079900799003a07b03300799007990330079900799a07b03300799007990330079900799) (by decide +kernel)
theorem c958 : K l808 l805 524289 := B (p:=1048573) (by decide) c956 c957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c959 : K l807 l813 524289 := page (size:=242) (bits:=0x1781dc0ee1df0af00399003836e5836e50af003990039a61df0af003a69003a690af003a69003a6903b82bc00e9a400e9a60af003a69003a6981dc0ee1df0af003836e660db99003836e660db990af003a69003a69877c2bc00e9a400e9a42bc00e9a400e9a40ee0af003a69003a6982bc00e9a07b0339903399003a07b0339903399a07b0339903399) (by decide +kernel)
theorem c960 : K l807 l805 524289 := B (p:=1048447) (by decide) c958 c959
theorem c961 : K l807 l805 262145 := W (by decide +kernel) c960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c962 : K l806 l814 262145 := page (size:=188) (bits:=0x203781dc0ee1df0af00399003990af0039900399877c2bc00e6400e642bc00e6400e640ee0af003990039982bc00e6400e6607703b02782bc00e6400e660af003990039902782bc00e6400e660af003990039903b02782bc00e6400e660af003990039a409e0af003990039a60af003a69003a69) (by decide +kernel)
theorem c963 : K l806 l805 262145 := B (p:=524287) (by decide) c961 c962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c964 : K l817 l815 524289 := page (size:=315) (bits:=0x3701785bc0ee00399800e640ee14f0039900399853c00e6400e6985bc0ee00399800e640ee14f0039a400e9a614f003a69003a6901785bc0ec09e00399800e6409e00399800e9a40ec09e14f0039a400e9a614f003a69003a69027853c00e9a400e9a614f003a69003a6985bc0ec09e003a69800e9a409e003a69800e9a40ec09e14f003a69003a69853c00e9a400e9a9027853c00e9a400e9a03399853c00e9a03399003a05b0339903399a03399) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c965 : K l819 l818 524289 := page (size:=48) (bits:=0xdc05e800e66800e6405e027800e6600399809e0039a6003a69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c966 : K l821 l820 524289 := page (size:=100) (bits:=0xdc05e03b800e660039980ee00399800e6901780ec09e00399800e69027800e69800e9a603b027800e9a6003a69027800e9a6003a69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c967 : K l823 l822 524289 := page (size:=422) (bits:=0x1785cc1dc0ec09e02b003990039980ac00e6400e6409e02b003990039980ac00e690039903b02780ac00e6400e6602b003a690039a409e02b003a690039a602b003a69003a6903b02786cc00e6400e661b3003990039874e6409e1b3003990039874e661b30039a400e1d399874e6617307703b02780ac00e60db9400e6602b003836e660db99003836e5836e6409e02b003a69003a6980ac00e9a400e9a40ec09e02b003a69003a6980ac00e9a400e9a409e02b003a69003a6980ac00e9a400e9a40ec09e1b30039a400e1d399874e661b3003a69003874e661d39902786cc00e9a400e1d399874e661b3003a69003874e661d399) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c968 : K l816 l824 524289 := page (size:=212) (bits:=0x1785cc1dc0ee1df02b003990039902b0039900399877c0ac00e6400e640ac00e6400e640ee02b003990039980ac00e6400e640ee1b3003990039986cc00e6400e6617307703b877c0ac00e6400e640ac00e6400e661df02b003990039902b003990039903b80ac00e6400e6602b003a690039a40ee1b3003990039986cc00e6400e61d399) (by decide +kernel)
theorem c969 : K l816 l822 524289 := B (p:=1048447) (by decide) c967 c968
theorem c970 : K l816 l820 524289 := B (p:=942079) (by decide) c966 c969
theorem c971 : K l816 l818 524289 := B (p:=912409) (by decide) c965 c970
theorem c972 : K l816 l815 524289 := B (p:=741679) (by decide) c964 c971
theorem c973 : K l816 l815 262145 := W (by decide +kernel) c972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c974 : K l597 l825 262145 := page (size:=349) (bits:=0x22532ab12b03785cc1dc0ee61df02b00399503b80ac00e6580ac00e6400e640ee6617307703b02780ac00e6400e6602b003990039902780ac00e6400e6602b003990039903b02780ac00e6400e6602b003990039902780ac00e6400e6602b003990039903b027986cc00e6400e6409e1b3003990039986cc00e6400e640de03b9800e6603b027800e6600399027800e6600399037a60279800e640de16f03b9903b9853c00e6400e6616f03b027800e6600399027800e660039903b027853c00e6400e6614f0039900399027853c00e6400e6614f0039900399) (by decide +kernel)
theorem c975 : K l597 l815 262145 := B (p:=524287) (by decide) c973 c974
theorem c976 : K l597 l805 262145 := B (p:=429823) (by decide) c963 c975
theorem c977 : K l597 l805 131073 := W (by decide +kernel) c976
theorem c978 : K l597 l707 131073 := B (p:=262111) (by decide) c952 c977
theorem c979 : K l597 l693 131073 := B (p:=235519) (by decide) c835 c978
theorem c980 : K l597 l679 131073 := B (p:=163819) (by decide) c819 c979
theorem c981 : K l597 l596 131073 := B (p:=149503) (by decide) c802 c980
theorem c982 : K l597 l596 65537 := W (by decide +kernel) c981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c983 : K l828 l826 131073 := page (size:=125) (bits:=0x200fa03b80ae6602ba69805e03b80ae819c01e6401e66801e6602ba0330079900799a0330079814e6401e05399814e6603b80ae819e9823e66a0539a602ba033a9aa4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c984 : K l830 l829 131073 := page (size:=144) (bits:=0x3f803e03780ee9a603b027a69027a6980dc05e03ba9a980eea6a405e03b027a9a9027a9a80cc01e6401e6603b027a819e66a06799027a80ce66a033a69817c03e80eea06796a033990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c985 : K l835 l831 524289 := page (size:=135) (bits:=0x5ea801e66aa63ba87ee9a6a1fba64f896c30c06e02f9980be6406e02f9980be9a430c06e9a406e9a9896c30c06e02f9a602fa6901b80be9a602fa690c301ba6a406ea6a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c986 : K l837 l836 524289 := page (size:=74) (bits:=0x5e03ba819c01e6401e66a033007a6a401ea6a603ba819ea87ee6608faaa0c301b9901b990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c987 : K l839 l838 524289 := page (size:=294) (bits:=0x207703b875c0ae0db895c31c76cdac19e66419e66661efa69836e1db814e660539987be05399814e640ae819e21b99886c23e6423e66a21b053990539a61d702ba0c71db033866e6619b99033a69033a69a1db033814e9a6053a6847e640ce053a6a6053a9a902ba033886e08399820e6621b820e66083a6900ee02ba07b067a11b083999823e08399820e6419e846c20e66608f820e9a6083a69a07b814ea824e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c988 : K l834 l840 524289 := page (size:=337) (bits:=0x207703b875c0ae0db895c31c76cdac19c01e655587bc01e6401e660db876c01e6587bc01e6401e640ae819c01e65a00799875c0ae831c76c0cc01e6401e640cc01e6401e640cc01e6401e66876c0cc01e6401e640cc01e6401e640ae80cc01e6401e6680cc01e6401e621b053990539903b80ae81ec19c01e6401e6419c01e6401e6681ec01e605399007814e660539980ae81ec0cc01e9a401e9a40cc01e9a401e9a681ec0cc01e0539a6053a69007814e9a6053a69033007814e9a6053a69007814e9a6053a69) (by decide +kernel)
theorem c989 : K l834 l838 524289 := B (p:=1048573) (by decide) c987 c988
theorem c990 : K l834 l836 524289 := B (p:=942079) (by decide) c986 c989
theorem c991 : K l834 l831 524289 := B (p:=912409) (by decide) c985 c990
theorem c992 : K l834 l831 262145 := W (by decide +kernel) c991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c993 : K l833 l841 262145 := page (size:=65) (bits:=0x22ab12b81dc0ee1d702b9902b99875c0ae9a40ae9a40ee02ba6980ae9a603ba9a9a9) (by decide +kernel)
theorem c994 : K l833 l831 262145 := B (p:=524287) (by decide) c992 c993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c995 : K l832 l842 262145 := page (size:=231) (bits:=0xf8aac4ae07703b875c0ae640ae661d702b9902b9903b80ae6602b9980ee9a6a62ab12b01781dc0ee1d702b836e660db940ae9a61d702ba6902ba6903b80ae9a602ba6981dc0ee1d702b836e660db9902ba69875c0ae9a40ae9a40ee02ba6980ae81ec0ce640ce6681ec0ce640ce6405e03ba9a980eea6a03399017aa6a9) (by decide +kernel)
theorem c996 : K l832 l831 262145 := B (p:=524221) (by decide) c994 c995
theorem c997 : K l832 l831 131073 := W (by decide +kernel) c996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c998 : K l827 l843 131073 := page (size:=426) (bits:=0x200f8aac4ac0de07703b9903b9981dc0ec09e6409e640ec09e602b9409e02b9602b940de03b9980ec09e6409e640de9809e662ab12b03701781dc0ee1df1d702b9902b940ae5877c75c0ae640ae640ae640ee02b9980ae6607703b877c75c0ae640ae640ae661df1d702b9902b9902b9903b80ae6602b9901781dc0ec09e1d702b9902b99875c0ae640ae6409e1d702b9902b99875c0ae640ae640ec09e02b9980ae6409e02b9980ae6607703b027875c0ae640ae661d702b9902b99027875c0ae640ae661d702b9902b9903b02780ae6602b9902780ae6602ba640dc05e03ba6980ee9a405e03b027a69027a6980ec09e9a409e9a40dc05e9a9017809e9a6027a69) (by decide +kernel)
theorem c999 : K l827 l831 131073 := B (p:=262111) (by decide) c997 c998
theorem c1000 : K l827 l829 131073 := B (p:=235519) (by decide) c984 c999
theorem c1001 : K l827 l826 131073 := B (p:=163819) (by decide) c983 c1000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1002 : K l845 l844 131073 := page (size:=69) (bits:=0x872c03e80ee6601780ee6603b80ae580ae6403e80ee6601780ee0af9982be6603b82be660af99) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1003 : K l847 l846 131073 := page (size:=122) (bits:=0xfe00f80de03b9980ec09e6409e6603701780ee6603b9901780ec09e6409e6603b027990279a605f00fa03b99805e03ba6980ee9a403e80ee9a601780ee9a603ba9a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1004 : K l849 l848 131073 := page (size:=445) (bits:=0x21cb05f00f894caac4ae17307703b9903b99603b99985bc0ee640ee662532ab12b01785cc1dc0ee640ee640ee6617307703b9903b980ae503b9901780ee6603b99017a6901785bc0ee640ee6616f03b9903b9900f894caac4ae17307703b9903b9903b9980ee66985bc0ee640ee662532ab12b01785cc1dc0ee602b940ee02b9602b9903b9985cc1dc0ee02b9980ae640ee02b9980ae640ee61b39901780ee6980ee9a405e9a405e16f03b9903b9853e6616f03ba6903b853e6614f9905f00fa07703b9903b99805e07703b9903b82be660af9981dc0ee0af9982be640ee0af9982be6403e81dc0ee640ee6601781dc0ee0af9982be640ee0af9982be6607703b82be660af9903b82be660af99) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1005 : K l416 l850 131073 := page (size:=377) (bits:=0x872c03e2532ab12b03799037990379903799894caac4ac0dc05e17307703b9903b99617307703b9903b9903b9901785cc1dc0ec09e6409e640ec09e6409e640ec09e6409e6617307703b027990279903b027990279903b027990279903701780ee6603b9901780ec09e6409e6603b02799027990370179a405e02799809e640dc05e16f03b9903b9985bc0ee640ee6405e16f03b027990279903b027990279985bc0ec09e6409e640ec09e6409e6403e037981dc0ec09e6409e640ec09e6409e6603701781dc0ee640ee6607703b9903b9901781dc0ec09e6409e640ec09e6409e6607703b027990279903b0279902799) (by decide +kernel)
theorem c1006 : K l416 l848 131073 := B (p:=262111) (by decide) c1004 c1005
theorem c1007 : K l416 l846 131073 := B (p:=235519) (by decide) c1003 c1006
theorem c1008 : K l416 l844 131073 := B (p:=163819) (by decide) c1002 c1007
theorem c1009 : K l416 l826 131073 := B (p:=149503) (by decide) c1001 c1008
theorem c1010 : K l416 l826 65537 := W (by decide +kernel) c1009
theorem c1011 : K l416 l596 65537 := B (p:=131071) (by decide) c982 c1010
theorem c1012 : K l416 l544 65537 := B (p:=126943) (by decide) c706 c1011
theorem c1013 : K l416 l502 65537 := B (p:=94207) (by decide) c646 c1012
theorem c1014 : K l416 l470 65537 := B (p:=81919) (by decide) c595 c1013
theorem c1015 : K l416 l432 65537 := B (p:=74167) (by decide) c555 c1014
theorem c1016 : K l416 l432 32769 := W (by decide +kernel) c1015
theorem c1017 : K l416 l430 32769 := B (p:=40639) (by decide) c511 c1016
theorem c1018 : K l416 l430 16385 := W (by decide +kernel) c1017
theorem c1019 : K l416 l428 16385 := B (p:=29209) (by decide) c510 c1018
theorem c1020 : K l416 l426 16385 := B (p:=26863) (by decide) c509 c1019
theorem c1021 : K l416 l424 16385 := B (p:=20479) (by decide) c508 c1020
theorem c1022 : K l416 l422 16385 := B (p:=18541) (by decide) c507 c1021
theorem c1023 : K l416 l422 8193 := W (by decide +kernel) c1022
theorem c1024 : K l416 l420 8193 := B (p:=16381) (by decide) c506 c1023
theorem c1025 : K l416 l418 8193 := B (p:=10159) (by decide) c505 c1024
theorem c1026 : K l416 l415 8193 := B (p:=9343) (by decide) c504 c1025
theorem c1027 : K l416 l415 4097 := W (by decide +kernel) c1026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1028 : K l853 l851 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1029 : K l855 l854 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1030 : K l857 l856 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1031 : K l859 l858 32769 := page (size:=47) (bits:=0x20ab197023a00fa03b99805e03b838e660e39980ee0e399838e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1032 : K l862 l860 65537 := page (size:=222) (bits:=0x65c08e803e12780ee6603b9a612701780ee9a603ba6901780ee9a603ba684ce66803e12780ee003a06799a067862c02e6402e6608f00b9900b99800e80ce18b043999862c10e01399988ec04e6404e6680ce18b00ba6900b88ee6623ba69862c02ea6a402e23ba6988ee9a4008e803e127aa087862e5862e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1033 : K l868 l863 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1034 : K l870 l869 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1035 : K l872 l871 2097153 := page (size:=372) (bits:=0x384ce087007810e013a12fa9a9a12f81ae8dcc06e2f302f9902f998bcc0be640be6406e2f302f9902f998bcc0be640be62af99a37301b8bcc0be62af9902f8abe662af998bcc0be2af56f9956f998abe640be2af998abe6406e2f302f8abd5be655be662af9902f8abe662af998bcc0be2af56f9956f998abe640be2af998abe6981ae8dcc06e02f8abe698abe9a602f8abe9a62afa6901b80be2afa698abe9a4d79980be2afa4d799a4d7998abe935e797999e5e66935e797999e5e668dcc06e02f8abe935e9b8e9a69b8ea6aa2f940000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1036 : K l875 l873 4194305 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1037 : K l877 l876 8388609 := page (size:=177) (bits:=0x7802e8dde878e3bb8dcd0bc06e6406e650bc06e6406e6637342f01b9901b9942f01b9901b99a37342f01b9e6c0be659e6c0be66406e02f9980be650bc06e79b02f9999e6c0be66406e02f9980be66a8dcd0bc06ea6a406ea6a942f01ba9aa406ea9aa90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1038 : K l874 l878 8388609 := page (size:=348) (bits:=0x1e00ba37784be6612f99a37784be1e399878e6612fa69802e8dde12f878e34b3bb8dcc06e6406e6637301b9901b998dcc06e6406e6634b8dcc06e6406e62f302f9902f998dcc06e6406e602f99878e3bb8dcc06e602f9901b980be6637301b980be6406e602f99a37301b80be6602f9901b80be6602f9984bea37301b8bce662f39a406e2f3998bce9a6a37301baa4d799aa4d7a3ce6e3163a9aa458ea9aa99b8e3dc58eaa6aa9163aaa48f7163aaaa8ce690a3ce6e3163aaaaa400) (by decide +kernel)
theorem c1039 : K l874 l876 8388609 := B (p:=16248703) (by decide) c1037 c1038
theorem c1040 : K l874 l876 4194305 := W (by decide +kernel) c1039
theorem c1041 : K l874 l873 4194305 := B (p:=5242807) (by decide) c1036 c1040
theorem c1042 : K l874 l873 2097153 := W (by decide +kernel) c1041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1043 : K l881 l879 8388609 := page (size:=393) (bits:=0x5b087007810e0138dde12f878e34b3bb9998d2e661e38eee66984bea6a01b998dde12f878c1ae34b3bb806e6601b99806e6634b3bb806e62f302f9902f99806e62f302f9902f99806e02f9980be641ae34b806e2f302f9902f998bcc0be640be6601b80be6602f998d2e01b8bcc0be640be662f302f9902f9a601b80be6602fa3ee668fb99878c1ae3bb806e02f9980be6601b80be6602f998eee01b80be6602fa69806e02f9e7e6679f9980be79f999e7e641ae806e02fa6980be9a6806e02fa9a980beaa374d7996a4d79984be06ba01b8bcea6a62f3aa6a9000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1044 : K l880 l882 8388609 := page (size:=207) (bits:=0x5b087007810e0138dde12f9998dde12f9984be66a12f99810e0138dde12f878e661e39984be9a637784be1e306b9906b99878c1ae641ae6612f81ae6606b99a84be1e398d2e5878e3bb969007810e0138dde878e66a6377a1e306b9906b99a06b99aa1e38eee5a4087007aa12f878e661e3990) (by decide +kernel)
theorem c1045 : K l880 l879 8388609 := B (p:=10485613) (by decide) c1043 c1044
theorem c1046 : K l880 l879 4194305 := W (by decide +kernel) c1045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1047 : K l867 l883 4194305 := page (size:=96) (bits:=0x205b087007810e01399a6043804e3779637796a401e043804e3779637796a6043804e377998dde66a421c01ea9aa401ea9aa9) (by decide +kernel)
theorem c1048 : K l867 l879 4194305 := B (p:=5242807) (by decide) c1046 c1047
theorem c1049 : K l867 l879 2097153 := W (by decide +kernel) c1048
theorem c1050 : K l867 l873 2097153 := B (p:=4194271) (by decide) c1042 c1049
theorem c1051 : K l867 l871 2097153 := B (p:=3438223) (by decide) c1035 c1050
theorem c1052 : K l867 l869 2097153 := B (p:=2991103) (by decide) c1034 c1051
theorem c1053 : K l867 l869 1048577 := W (by decide +kernel) c1052
theorem c1054 : K l867 l869 524289 := W (by decide +kernel) c1053
theorem c1055 : K l867 l863 524289 := B (p:=1048573) (by decide) c1033 c1054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1056 : K l866 l884 524289 := page (size:=258) (bits:=0x17a02b0e3003a05b08700799007990870079900799a0870079900799003a0870079900799a0870079900799003a0870079900799a0870079900799a02b0e3003a05b0878a1c10e6410e662870439904399087a69a0878a1c02e6402e6628700b9900b99003a087810e6604399a087802e9a600ba69003a087814e660539804e66821e05300ba6900ba69814c02e9a900ba9a9) (by decide +kernel)
theorem c1057 : K l866 l863 524289 := B (p:=655351) (by decide) c1055 c1056
theorem c1058 : K l866 l863 262145 := W (by decide +kernel) c1057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1059 : K l865 l885 262145 := page (size:=102) (bits:=0x2127a02b0e3003a690039a400e69a02b0e300384ce66133987fc21e6421e6400e1339984ce61ff087990879900384ce66133821e661ff0879908799) (by decide +kernel)
theorem c1060 : K l865 l863 262145 := B (p:=524287) (by decide) c1058 c1059
theorem c1061 : K l865 l863 131073 := W (by decide +kernel) c1060
theorem c1062 : K l865 l863 65537 := W (by decide +kernel) c1061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1063 : K l864 l886 65537 := page (size:=33) (bits:=0xa00f849e9a6127017a69017a680ac38e59) (by decide +kernel)
theorem c1064 : K l864 l863 65537 := B (p:=131071) (by decide) c1062 c1063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1065 : K l861 l887 65537 := page (size:=135) (bits:=0x23a00f849e6612701799017980ee66803e12780ee6603b99849c05e03b9980ee602b0e300399501780ee02b0e300399580ac38c00e6400e6400e6603b80ac38c00e6400e6400e6602b0e3003990039900399) (by decide +kernel)
theorem c1066 : K l861 l863 65537 := B (p:=126943) (by decide) c1064 c1065
theorem c1067 : K l861 l860 65537 := B (p:=94207) (by decide) c1032 c1066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1068 : K l889 l888 65537 := page (size:=371) (bits:=0x1970238a3e00fa6017998c9c03e9805e603b9900fa601780ee6603b998a3e00fa07703b9903b99805e07703b9903b9981dc0ee640ee6632700fa03b99805e03b800e660039980ee00399800e6403e80ee00399800e6601780ee003a69800e9a603b800e9a6003a46f0339903399a46f03399033990238a3e00fa07799805e0779981de6632700fa9805ea6a403ea9805ea9aa628f803e81de2730039900399800e6601781de273003a69003a69800e9a607789cc00e9a400e9a08799800e81ec21e6421e6681ec21e6421e64) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1069 : K l852 l890 65537 := page (size:=275) (bits:=0x1970238a3c7ce00f98aac4ac05e65600f9805e6632700f9805e6403e6017998a3c7ce00f8aac4ae6662ab12b017990179901799803e9805e6632700fa60179900fa601780ee6603b990238a3c7ce00f84ae6612b0179901799803e9805e6632700fa60179900fa60179a628f1f3803e12b9984ac05e0779981de6405e9a600fa9805e9a632700fa9805e9a403ea6017a02b0039900399a02b0039900399) (by decide +kernel)
theorem c1070 : K l852 l888 65537 := B (p:=94207) (by decide) c1068 c1069
theorem c1071 : K l852 l860 65537 := B (p:=81919) (by decide) c1067 c1070
theorem c1072 : K l852 l860 32769 := W (by decide +kernel) c1071
theorem c1073 : K l852 l858 32769 := B (p:=40639) (by decide) c1031 c1072
theorem c1074 : K l852 l858 16385 := W (by decide +kernel) c1073
theorem c1075 : K l852 l856 16385 := B (p:=29209) (by decide) c1030 c1074
theorem c1076 : K l852 l854 16385 := B (p:=20479) (by decide) c1029 c1075
theorem c1077 : K l852 l854 8193 := W (by decide +kernel) c1076
theorem c1078 : K l852 l851 8193 := B (p:=10159) (by decide) c1028 c1077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1079 : K l892 l891 8193 := page (size:=284) (bits:=0x22c3a0ab19702382de1cb00f9900f99803e660b7872c03e6403e6600fa60179902382de1cb00f9900f99803e60179982de1cb00fa60179900fa601799803e9805e6919702382de00f99803e9805e660b7803e9805e6600fa601780ee6603b9902382de00fa601799803e9805e9a60b7803e9805e9a600fa9805e800e66800e66865c08e803e80ee9a9805e03ba801e66a033007a69007a6a8ee640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1080 : K l894 l893 16385 := page (size:=195) (bits:=0x187a1c70ab19702387ce587ce6408e1f39987ce6465c08e9a408e9a42ac65c08e9a408e9a465c08e9a408e9a00f99a0ab197023a00f99a00f9805e6408e803e601799a00fa601799197023a00f9805e66803e9805e603b99023a00fa601799a00fa9805e9a0b30039900399) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1081 : K l351 l895 16385 := page (size:=407) (bits:=0x61cb0d33e3878afc71c2ac65c08e6408e6465c08e60b799023982de642ac65c08e60b799023982de6465c08e60b799023982de6471c2ac65c08e6408e6465c08e690239a42ac65c08e690239a465c08e690239a60ab197023982de6408e60b799197023982de6408e60b799995e19702399023982de665d7197023982de6408e60b799197023982de6408e0b79982de66387871c65c08e690239a465c08e9a408e9a61970239a408e9a4b0e8afc2ac65c08e0b79982de6408e0b79982de6465c08e0b79982de6408e0b79982de600f990ab197023a69023a69197023a69023a6803e66865c08e9a00f99023a00f99a00f99) (by decide +kernel)
theorem c1082 : K l351 l893 16385 := B (p:=18541) (by decide) c1080 c1081
theorem c1083 : K l351 l893 8193 := W (by decide +kernel) c1082
theorem c1084 : K l351 l891 8193 := B (p:=10159) (by decide) c1079 c1083
theorem c1085 : K l351 l851 8193 := B (p:=9343) (by decide) c1078 c1084
theorem c1086 : K l351 l851 4097 := W (by decide +kernel) c1085
theorem c1087 : K l351 l415 4097 := B (p:=8191) (by decide) c1027 c1086
theorem c1088 : K l351 l355 4097 := B (p:=7933) (by decide) c503 c1087
theorem c1089 : K l351 l353 4097 := B (p:=5839) (by decide) c433 c1088
theorem c1090 : K l351 l350 4097 := B (p:=5119) (by decide) c432 c1089
theorem c1091 : K l351 l350 2049 := W (by decide +kernel) c1090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1092 : K l898 l896 4097 := page (size:=196) (bits:=0x12e1a78b0e37b82ac08e0b79982de6408e0b79982de00f99803e660ab02382de618f00f9960b7872c63c03e6403e6403e6618f00f9900f9902382de00f99803e660b7803e6600f9805e6637b808e803e66803e601799808e803e9805e66803ea6017a06f0039900399a06f00399003990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1093 : K l901 l899 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1094 : K l904 l902 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1095 : K l906 l905 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1096 : K l908 l907 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1097 : K l910 l909 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1098 : K l912 l911 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1099 : K l914 l913 65537 := page (size:=37) (bits:=0x8e0b70bf803e51ba06f887e15f99857e66857e6400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1100 : K l917 l915 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1101 : K l920 l918 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1102 : K l922 l921 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1103 : K l924 l923 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1104 : K l926 l925 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1105 : K l929 l927 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1106 : K l931 l930 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1107 : K l934 l932 8388609 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1108 : K l936 l935 8388609 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1109 : K l938 l937 16777217 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1110 : K l940 l939 16777217 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1111 : K l942 l941 33554433 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1112 : K l944 l943 33554433 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1113 : K l946 l945 33554433 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1114 : K l948 l947 33554433 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1115 : K l950 l949 134217729 := page (size:=321) (bits:=0x157a91cd76c06e25f02f873e90edb9e56e79690ee66a43b9902fa90ee66a43ba69897c0be1cfa43b6e7977ca5e64a5e6696e7977ca5e64a5e669a43b977e665dfa66a43b977ca5e9a4a5e9a65df297a57799a57799297a9a902fa90eea57799a95dea0ee66a401b897ea43b8a5e6629799a90eea9aaa9176c06e25f02f873e9b9e5df297a3fe577a69a9a3fe577a69a9297aa6aa6aa3f577a83ba69aa9577a83baa4399aa4000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1116 : K l953 l951 268435457 := page (size:=114) (bits:=0xa7a301b897ca8e0efa6eb8a5e66297998c4e978ca5e9a4a5e9a9a297aa4799a983be9baea0fe40ea10e66907a10e9a6843a69903aa6907a9aa400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1117 : K l952 l954 268435457 := page (size:=454) (bits:=0x29e8d5ac06e25f02f2a38c1de9c3bc73e6473e650ef1cf9473e663070ef990ef992a38c1de9c3be643be643be663070ef990ef9902f8c1c3be643be663070ef990ef99897c0bca8e3077a70ef1cf991cf990ef1cf991cf990ef1cf991cf998c1c3be643be64a8e3077a70ef990ef990ef998c1c3be643be640be3070ef990ef998c1c3be643be6406e02f2a383bc73e6473e660ef992a383be660ef9980bca8e0ef1cf991cf9983be64a8e0ef9983be6406e57b02f8c1c3bc73e6473e643bc73e6473e663070ef990ef9902f8c1c3bc73e6473e643bc73e6473e663070ef990ef9995ec0be3070ef1cf991cf990ef1cf991cf998c1c3be6313990ef9902f8c1c3bc73e6473e3139990ef1cf991cf8c4e6663070efa6313990efa631399) (by decide +kernel)
theorem c1118 : K l952 l951 268435457 := B (p:=303792127) (by decide) c1116 c1117
theorem c1119 : K l952 l951 134217729 := W (by decide +kernel) c1118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1120 : K l933 l955 134217729 := page (size:=178) (bits:=0x2117a7a356b5db01b897c0bca8e64a8e640be6625f02f2a3992a39902f9901b897ca8e5625f2a39995db01b80bca8e52a39980bca8e64a8e6406e2a3962a3995db01b95ec0be640be6657b02f9902f9901b95ee6657b99a7a301b897ca8e66625f2a3a69a406e57b9a657ba69) (by decide +kernel)
theorem c1121 : K l933 l951 134217729 := B (p:=260045791) (by decide) c1119 c1120
theorem c1122 : K l933 l949 134217729 := B (p:=153064063) (by decide) c1115 c1121
theorem c1123 : K l933 l949 67108865 := W (by decide +kernel) c1122
theorem c1124 : K l933 l949 33554433 := W (by decide +kernel) c1123
theorem c1125 : K l933 l947 33554433 := B (p:=67108351) (by decide) c1114 c1124
theorem c1126 : K l933 l945 33554433 := B (p:=66572383) (by decide) c1113 c1125
theorem c1127 : K l933 l943 33554433 := B (p:=65011447) (by decide) c1112 c1126
theorem c1128 : K l933 l941 33554433 := B (p:=38273023) (by decide) c1111 c1127
theorem c1129 : K l933 l941 16777217 := W (by decide +kernel) c1128
theorem c1130 : K l933 l939 16777217 := B (p:=33548287) (by decide) c1110 c1129
theorem c1131 : K l933 l937 16777217 := B (p:=33292033) (by decide) c1109 c1130
theorem c1132 : K l933 l937 8388609 := W (by decide +kernel) c1131
theorem c1133 : K l933 l935 8388609 := B (p:=16252861) (by decide) c1108 c1132
theorem c1134 : K l933 l932 8388609 := B (p:=12058531) (by decide) c1107 c1133
theorem c1135 : K l933 l932 4194305 := W (by decide +kernel) c1134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1136 : K l928 l956 4194305 := page (size:=334) (bits:=0x205b828c10c15e01f07f013a1779685de6404ea6a41fc04ea6a404ea6a601f013a9a9013a9a81ae6415e01fa17799a9807ea6a9043057807c1fc04e85de6685de6404ea6a41fc04ea6a06b99013aa6a06b99807c04ea6a11706b9906b99013aa6a06ba69057807e85de66a9807ea9aa806e660a3057807c1fe85de11799a6a907faa9aa806e9a601fa845e9a4057807c1fe85de117a69a91cc06e6406e66aa01ba30799a307a690) (by decide +kernel)
theorem c1137 : K l928 l932 4194305 := B (p:=8126431) (by decide) c1135 c1136
theorem c1138 : K l928 l932 2097153 := W (by decide +kernel) c1137
theorem c1139 : K l928 l930 2097153 := B (p:=4194271) (by decide) c1106 c1138
theorem c1140 : K l928 l927 2097153 := B (p:=2991103) (by decide) c1105 c1139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1141 : K l959 l957 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1142 : K l962 l960 8388609 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1143 : K l964 l963 16777217 := page (size:=183) (bits:=0x15e01f09f013a177157a936c06e6406e66a4db01b9901b99157a91cd36c06e9a406e9a536c06e9a406e9a6a4734db01ba0ef99a0ef9901ba0ef99a0efa6313994db01ba0ef98c4e6683be98c4e6406e83be98c4e6683bea6313a90b5e3995e399a90b9900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1144 : K l966 l965 16777217 := page (size:=327) (bits:=0x201f09f013a1578b5e990de662d7a643799a1578b5c1ae806e66806e6906b90de01b9a601ba6990de01ba69806e9a62d706ba01ba69a01ba6a92c8bc3be643be648bc3be643be641ae437806e9a0ef99806e83be6683be66437806e83be6683be90f99a43cc4e64c4e6601ba0efa98c4e9a683bea98c4e978e9a6a9013a8b5e936cfbc06e6406e64fbc06e6406e66437936cfbc06e6901b9a4fbc06e6901b9a64db3ef01ba6901ba693ef01ba6901ba690) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1145 : K l961 l967 16777217 := page (size:=192) (bits:=0x201f09f013a1771578b5e58b5e6455e9a685dc55e2d706b9906b998b5c1ae641ae6455e06b9981ae6404e85de2d799a685de2d706ba6906b90de664379981ae9a427c04e855ea6a6855e06ba01b99a01b9981ae806e66806e69013aa936cfbc06e6406e64fbc06e6406e64) (by decide +kernel)
theorem c1146 : K l961 l965 16777217 := B (p:=33548287) (by decide) c1144 c1145
theorem c1147 : K l961 l963 16777217 := B (p:=23928823) (by decide) c1143 c1146
theorem c1148 : K l961 l963 8388609 := W (by decide +kernel) c1147
theorem c1149 : K l961 l960 8388609 := B (p:=16252861) (by decide) c1142 c1148
theorem c1150 : K l961 l960 4194305 := W (by decide +kernel) c1149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1151 : K l958 l968 4194305 := page (size:=168) (bits:=0xa0530a3057807c04e9a404e9a601f013a69013a6a415e01f013a69013a6a601f013a9a9013a9a90a3057807c04e9a404ea6a601f013a9a9013a9a9057807c04e85de6685de6404ea6a601f013a9a9013aa6a06b99) (by decide +kernel)
theorem c1152 : K l958 l960 4194305 := B (p:=8126431) (by decide) c1150 c1151
theorem c1153 : K l958 l960 2097153 := W (by decide +kernel) c1152
theorem c1154 : K l958 l957 2097153 := B (p:=4194271) (by decide) c1141 c1153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1155 : K l971 l969 4194305 := page (size:=117) (bits:=0x4fa0a305700b807e85de66a9807e85de9a6a829e6402e01faa6aa601faa0a799015c02e01fa177a69aa9807e85de829e66829e6400b807eaa40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1156 : K l974 l972 4194305 := page (size:=164) (bits:=0x835c18e05700b807c27c1fe85dc55e117a69845e806e66806e6455ea4735db01b9901b995db01b9901b99a91cc06e602f9901b980be66855ea01ba9a901fe85de117a3ef01b80be9a602fa91396a406e02fa6a602fa91399a90000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1157 : K l973 l975 4194305 := page (size:=435) (bits:=0x835e0a305700b807c1fe9a41fea6a601f07fa17796a41fea6a402e01fa9a9807ea6a905700b807c1fe85de66a41fea6a601f07fa17799a907faa6a900b807ea6a9807ea11799aa0a799828c15c02e01f07fa17799a907faa6a9807c1fe85de11799a6a907faa0a799aa0a7806e9a9806ea6a402e01fa845e66aa601fa845e0a79806e660a7806e6601b99015c02e01f07fa177845e669aa41feaa6aa01ba9a9807c1fe85de117829e01b99806e660a7806e6601b99a0a791cc06e602f9901b980be6647301b80be6602f9901b80be6602f99000b807ea117a01b99a01b990) (by decide +kernel)
theorem c1158 : K l973 l972 4194305 := B (p:=8126431) (by decide) c1156 c1157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1159 : K l978 l976 8388609 := page (size:=324) (bits:=0x815c02e23f01f07fa17799a907faa6a907fa9a988fc07c1fe85de11799a6a907faa0a799aa0a79907faa6a829e6402e23f01fa845e66aa6a988fc07ea117829e660a799aa0a7996c06e30f02f8a7e66902fa698c3c0be29f99a40be9a406e7ab02f8a7e66902f8a7e6699eac0be29f99a902f8a7e99a9996c06e02fa6a602fa9a901b9eac0bea6a40bea6a67ab02fa9a902fa9aa6a829e01b80be29faa6a9aaa90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1160 : K l977 l979 8388609 := page (size:=231) (bits:=0x205700b88fc07c27c1fe9a41fe9a427c1fe855e66855e641fea6a427c1fe9a41fe9a623f01f09f07fa1771579915799a1579907fa17799a909f07fa15799a1579907fa9a909f07fa15799a1579907fa9a900b88fc07c27e855e66a427e855e66a427e855e66a623f01f09fa15799a909fa157a69aa427e855e66a9) (by decide +kernel)
theorem c1161 : K l977 l976 8388609 := B (p:=16252861) (by decide) c1159 c1160
theorem c1162 : K l977 l976 4194305 := W (by decide +kernel) c1161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1163 : K l970 l980 4194305 := page (size:=144) (bits:=0x2828c15c02e23f01f07f9907fa6907f9988fc07c1fe9a41fe9a41fe6402e23f01fa69988fc07e9a6905700b88fc07c1fe9a41fe9a41fe6623f01f07fa6907fa6907fa6900b88fc07e9a6988fc07e9a69) (by decide +kernel)
theorem c1164 : K l970 l976 4194305 := B (p:=8126431) (by decide) c1162 c1163
theorem c1165 : K l970 l972 4194305 := B (p:=7535167) (by decide) c1158 c1164
theorem c1166 : K l970 l969 4194305 := B (p:=5200903) (by decide) c1155 c1165
theorem c1167 : K l970 l969 2097153 := W (by decide +kernel) c1166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1168 : K l982 l981 4194305 := page (size:=280) (bits:=0x4f816e0a3057807c04e6404e6601f0139901399057807c04e6404e6601f01399013a69828c15e01f99807e9a415e01fa69807e9a605b063815e01f09f013a69013a6909f013a69013a69807c27c04e9a404e9a427c04e9a404e9a9815e01f013a69013a9a9807c04ea6a404ea6a418e057807c27e9a1779427e855e66a601f09fa15799a909fa15799aa6057807e85de66a9807eaa4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1169 : K l985 l983 4194305 := page (size:=428) (bits:=0x835c18e043057807c27c1fc04e6404e641fc04e690139909f07f013a690139a41fc04e9a404e9a601f09f013a69013a6909f013a69013a69057807c27e6427e9a601f09fa6909fa69810c15e01f07f013a69013a6907f013a69013a69807c04e9a404e9a415e01fa69807e9a418e043057807c27c1fc04e9a404e9a41fc04e9a404e9a427c1fc04e9a404e9a41fc04e9a404e9a601f09f013a69013a6909f013a6855e6404ea6a415e01f09fa6909fa69807c27e9a427e855e66a6043057807c1fc04e9a1779404e9a907f013a9a9013a9a9807c04ea6a404ea6a06b99057807e85de5a9807ea6a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1170 : K l984 l986 4194305 := page (size:=214) (bits:=0x20d7828c10c15e01f07f013990139907f0139901399807c04e6404e6415e01f99807e6410c15e01f07f013990139907f0139901399807c04e6404e6415e01f99807e660a3043057807c1fc04e6404e641fc04e6404e6601f0139901399057807e6601f99043057807c1fc04e6404e641fc04e6404e6601f0139a404e9a415e01f99807e69) (by decide +kernel)
theorem c1171 : K l984 l983 4194305 := B (p:=8126431) (by decide) c1169 c1170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1172 : K l919 l987 4194305 := page (size:=445) (bits:=0x13e05b828c10c15e23f01f07f0139941fc04e6404e6588fc07c04e6404e65057988fc07e6504305788fc07c1fc04e6404e641fc04e6404e6588fc07c04e6404e6505788fc07e6588fc07e65828c15e01f07f9907f99807e6415e01f07f9907f99807e6605b063810c15e23f01f09f07f013990139907f013990139909f07f013990139907f013990139909f07f013990139907f013990139988fc07c27c04e6404e6427c04e6404e6427c04e6404e6415e23f01f09f9909f9909f9988fc07c27e6427e6427e6604305788fc07c1fc04e6404e641fc04e6404e641fc04e6404e6623f01f013990139a404e6415e23f01f99988fc07e66418e057807c27c1fe641fe6427c1fe641fe6601f09f9909f9a6057807c1fe641fe9a601fa69) (by decide +kernel)
theorem c1173 : K l919 l983 4194305 := B (p:=7535167) (by decide) c1171 c1172
theorem c1174 : K l919 l981 4194305 := B (p:=5200903) (by decide) c1168 c1173
theorem c1175 : K l919 l981 2097153 := W (by decide +kernel) c1174
theorem c1176 : K l919 l969 2097153 := B (p:=4194271) (by decide) c1167 c1175
theorem c1177 : K l919 l957 2097153 := B (p:=2991103) (by decide) c1154 c1176
theorem c1178 : K l919 l927 2097153 := B (p:=2620927) (by decide) c1140 c1177
theorem c1179 : K l919 l927 1048577 := W (by decide +kernel) c1178
theorem c1180 : K l919 l927 524289 := W (by decide +kernel) c1179
theorem c1181 : K l919 l927 262145 := W (by decide +kernel) c1180
theorem c1182 : K l919 l925 262145 := B (p:=524287) (by decide) c1104 c1181
theorem c1183 : K l919 l923 262145 := B (p:=507901) (by decide) c1103 c1182
theorem c1184 : K l919 l921 262145 := B (p:=470947) (by decide) c1102 c1183
theorem c1185 : K l919 l918 262145 := B (p:=429823) (by decide) c1101 c1184
theorem c1186 : K l919 l918 131073 := W (by decide +kernel) c1185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1187 : K l989 l988 262145 := page (size:=23) (bits:=0x3ea06f003a6a400ea6a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1188 : K l993 l990 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1189 : K l995 l994 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1190 : K l997 l996 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1191 : K l999 l998 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1192 : K l1001 l1000 4194305 := page (size:=83) (bits:=0x32e15f007892c15e013a137a9a9a13781aea45c06e6901b99a91701ba6901ba6981ae806e9a6806ea6a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1193 : K l992 l1002 4194305 := page (size:=404) (bits:=0xcb857c01e34f2df24b04305781fc04e9a404e9a6013a69057a9a904305781fc04e9a404e9a6013a69057a9a9057804e9a6013a6904305781fc04e9a404e9a6013a69057a9a98d3cb7c10c15e07f013a69013a69804e84de6684de6415ea6a13799057804e9a9804ea6a410c15e07f013a9a9013a9a9804ea6a415ea9aa9007810e013a69a9810e013a9a9aa6147007815e07fa9a9aa605781fea9aa9aaa6ef01b80be7af96980be7af99a406ea6a401e05781fea9aa9aaa01b80be7afa69a980be7afa9a9aa4) (by decide +kernel)
theorem c1194 : K l992 l1000 4194305 := B (p:=5200903) (by decide) c1192 c1193
theorem c1195 : K l992 l1000 2097153 := W (by decide +kernel) c1194
theorem c1196 : K l992 l998 2097153 := B (p:=4194271) (by decide) c1191 c1195
theorem c1197 : K l992 l996 2097153 := B (p:=3438583) (by decide) c1190 c1196
theorem c1198 : K l992 l994 2097153 := B (p:=2620927) (by decide) c1189 c1197
theorem c1199 : K l992 l994 1048577 := W (by decide +kernel) c1198
theorem c1200 : K l992 l994 524289 := W (by decide +kernel) c1199
theorem c1201 : K l992 l990 524289 := B (p:=1048573) (by decide) c1188 c1200
theorem c1202 : K l992 l990 262145 := W (by decide +kernel) c1201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1203 : K l991 l1003 262145 := page (size:=104) (bits:=0xa81bc2bc00e21f0cb990cb99887e15f96400e21f0cb857e590cb857e59887e15f99857e642bc00e0cb857e5851e66857e6400e0cb857e6614799a15f99) (by decide +kernel)
theorem c1204 : K l991 l990 262145 := B (p:=524287) (by decide) c1202 c1203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1205 : K l1007 l1004 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1206 : K l1009 l1008 524289 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1207 : K l1012 l1010 8388609 := page (size:=174) (bits:=0x7802e01fa9a9807ea6a600b807ea6f311795aa601fa9bcc45e0a7999829e66a829e91b01b80be3c729f94a7e58f1e6602f8f1ca7e64a7e663c79901ba3c799a3c799a46c06e02f8f1e663c79980be3c79a63c7a6901ba3c799a3c7a69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1208 : K l1014 l1013 8388609 := page (size:=413) (bits:=0x902cb7c15c02e01f07fa1771379913799a1379907fa13799a13799807c1fe85dc4de644de6684de641fe84de9a684de9a402e01fa13799a137a69807e84de6f31179999bcc45e66684de9a0a79905700b807e85de66a601fa17799aa402e01fa9aa601fa9bce66a829e01ba6a601ba9a905700b807c1fe85de66a41fea6a9807c1fe85de117969aa41fea9aa0a79900b807ea11796a9807ea117829e660a799aa0a7806e84702f8a7e9a6a902f8a7ea6a6a9a11c0be29fa9aa6aa40be29faa6aa6aaa9806e84702faaa93e9a94e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1209 : K l1011 l1015 8388609 := page (size:=231) (bits:=0x902cb7c92c15c02e01f07fa6907fa69807c1fe9a41fe84de6684de6402e01fa684de6601fa13799a1379905700b807c1fe9a41fe9a601f07fa6907fa9a900b807e9a9807ea6a415c02e01fa69807e9a900b807e9a9807ea6a415c02e01f07fa6907fa69807c1fe85de5a907fa9a900b807ea6a601fa9a9) (by decide +kernel)
theorem c1210 : K l1011 l1013 8388609 := B (p:=16777183) (by decide) c1208 c1209
theorem c1211 : K l1011 l1010 8388609 := B (p:=16249951) (by decide) c1207 c1210
theorem c1212 : K l1011 l1010 4194305 := W (by decide +kernel) c1211
theorem c1213 : K l1011 l1010 2097153 := W (by decide +kernel) c1212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1214 : K l1006 l1016 2097153 := page (size:=459) (bits:=0x832e15f007902cb7c92c10c15e01f07f013990139907f0139901399807c04e6404e6415e01f99807e6410c15e01f07f013990139907f0139901399807c04e6404e6415e01f99807e6415e01f0139901399807c04e6404e6410c15e01f07f013990139907f0139901399807c04e6404e6415e01f99807e6640b2df043057807c1fc04e6404e641fc04e6404e6601f0139901399057807e6601f99057807c04e6404e6601f0139901399043057807c1fc04e6404e641fc04e6404e6601f0139901399057807e6601f99007810e01f0139901399807e66043807c04e6404e6601f99851c01e057807c1fe641fe6601f99815e01f07fa641fe9a601fa69007815e01f07fa641fe9a601fa69815e01f07fa6907fa69807e9a9) (by decide +kernel)
theorem c1215 : K l1006 l1010 2097153 := B (p:=4194271) (by decide) c1213 c1214
theorem c1216 : K l1006 l1010 1048577 := W (by decide +kernel) c1215
theorem c1217 : K l1006 l1010 524289 := W (by decide +kernel) c1216
theorem c1218 : K l1006 l1008 524289 := B (p:=1048573) (by decide) c1206 c1217
theorem c1219 : K l1006 l1004 524289 := B (p:=574801) (by decide) c1205 c1218
theorem c1220 : K l1006 l1004 262145 := W (by decide +kernel) c1219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1221 : K l1005 l1017 262145 := page (size:=45) (bits:=0x946e800e0cb99a651f800ea05799a815c02e9a402e9a4) (by decide +kernel)
theorem c1222 : K l1005 l1004 262145 := B (p:=524287) (by decide) c1220 c1221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1223 : K l1020 l1018 524289 := page (size:=260) (bits:=0x5e51f81bc00e08b816c01e05799815e6401e05799815e660d7007815e6605799007815e6605799822e007815c02e6402e6605700b9a402e9a60d7007815c02e6900ba69815c02e9a402e9a401e05700ba6900ba69815c02e9a402e9a400e816c01e057804e6601399815e01399804e6401e057a69815e9a6801e05700ba9a900ba9a9815c02ea6a900baa6a90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1224 : K l1024 l1021 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1225 : K l1026 l1025 2097153 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1226 : K l1028 l1027 4194305 := page (size:=389) (bits:=0x28b8c15e01f013a1779bde47e32399a6323999bde9a685de6f791f06b8c8e0c301b9901b99806e66323830c06e6406e6601b9906ba0c301b9901b99a0c301b9a406e6906b8c8e0c301b9901b9a601b9a6323830c06e9a406e9a601ba699bdc1ae91cc30c06e9a406e9a430c06e9a406e9a9a4730c301ba6a406ea6a430c06ea6a406ea6a906ba4730c301ba9a901ba9aa430c06ea6a901baa6a9a4730c301baa6a90ee9a406ea90ee9a40c301baaaaa4004ea6f7a0c301b8a8ea9aa62a3aa297a69006e2a3aa297a69000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1227 : K l1023 l1029 4194305 := page (size:=142) (bits:=0x28b8c10c15e01f07f013a69013a6907f013a69013a69807c04e9a404e9a415e01fa69807e9a410c15e01f07f013a69013a6907f013a69013a69807c04e9a9013a9a9057807e9a601fa9a9) (by decide +kernel)
theorem c1228 : K l1023 l1027 4194305 := B (p:=5200903) (by decide) c1226 c1227
theorem c1229 : K l1023 l1027 2097153 := W (by decide +kernel) c1228
theorem c1230 : K l1023 l1025 2097153 := B (p:=4194271) (by decide) c1225 c1229
theorem c1231 : K l1023 l1021 2097153 := B (p:=2620927) (by decide) c1224 c1230
theorem c1232 : K l1023 l1021 1048577 := W (by decide +kernel) c1231
theorem c1233 : K l1023 l1021 524289 := W (by decide +kernel) c1232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1234 : K l1022 l1030 524289 := page (size:=331) (bits:=0xa06f003887e00799801e62e30579905799887e0078b8c15c02e6402e6415c02e6402e662e305700b9900b9905700b9900b99801e2e305700b9900b9905700b9900b998b8c15c02e6402e6415c02e6402e6400e801e2e3043057990579904305799057998b8c10c15e6415e6410c15e6415e66801e2e305700b9807c1fe507f9402e01f99807e6415c02e01f07f941fe6601f07f9907f9900b807e6601f998b8c15c02e01f07f941fe6601f07f9907f9900b807e6601f9905700b807c1fe641fe6601f07f9907f9900b807e6601f99) (by decide +kernel)
theorem c1235 : K l1022 l1021 524289 := B (p:=1048573) (by decide) c1233 c1234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1236 : K l1032 l1031 524289 := page (size:=321) (bits:=0x281bc0ac00e21f24708b0cb816c57e6457e66147990cb835c57e6457e660d71479914799a432e05b15f9915f99851e6621f24708b857e660d715f9915f99a615f99003832e15f99851e66857e34f05305700b9900b9905700b9900b99640ac00e2470cb816c57e6457e661479815e669891e15f8b7c15c02e6402e6415c02e6402e6600b99a05700b9900b99003832e15f814c15e6415e6605399851e0530579905799814c15e6415e66857e05305700b9900b9905700b9900b9807e6605300b9900b99) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1237 : K l1019 l1033 524289 := page (size:=165) (bits:=0xa06f02b003887c91c22c32e6432e66432e6621f24708b857c01e6599857c01e65003832e66857c01e6502b003891c32e05b15f007990079915f00799614700799007999891e15f0079900799801e6400e0cb857c01e6401e661470079900799a15f0079900799) (by decide +kernel)
theorem c1238 : K l1019 l1031 524289 := B (p:=1048573) (by decide) c1236 c1237
theorem c1239 : K l1019 l1021 524289 := B (p:=730111) (by decide) c1235 c1238
theorem c1240 : K l1019 l1018 524289 := B (p:=574801) (by decide) c1223 c1239
theorem c1241 : K l1019 l1018 262145 := W (by decide +kernel) c1240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1242 : K l916 l1034 262145 := page (size:=134) (bits:=0x251b243a06f02b0039887c91c22e550039902b003891c32e562479400e0cb969a06f003887e6621f99003a69947e06f003822e6608b99003a6981bc00e08b99822e84b999003a84b05b9905b99a84b99) (by decide +kernel)
theorem c1243 : K l916 l1018 262145 := B (p:=524287) (by decide) c1241 c1242
theorem c1244 : K l916 l1004 262145 := B (p:=470947) (by decide) c1222 c1243
theorem c1245 : K l916 l990 262145 := B (p:=429823) (by decide) c1204 c1244
theorem c1246 : K l916 l988 262145 := B (p:=362203) (by decide) c1187 c1245
theorem c1247 : K l916 l988 131073 := W (by decide +kernel) c1246
theorem c1248 : K l916 l918 131073 := B (p:=253951) (by decide) c1186 c1247
theorem c1249 : K l916 l915 131073 := B (p:=149503) (by decide) c1100 c1248
theorem c1250 : K l916 l915 65537 := W (by decide +kernel) c1249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1251 : K l1036 l1035 131073 := page (size:=385) (bits:=0x2fe3e718f00f890e81bc0ae640ae6681be66243017a06f02b887c91c22e6666902b891e669a06f02b887c91c22e6666902b891e66857e5017a06f887e66801e6681be21fa69a8b8c15e6415e6403eaa6017aa15f0079900799aa15f902cb7c15e07f99a415e9a415e07f99a6a403ea06fa69805e81be801e05799815e66801e057a69815e9a4863c3dc03ea06f02b887c22c13e9818e6413e0d799835c18e6418e6413e9818e6604fa60639902b813e9818e05799815e6604fa0530a305799057990a30579905799818e0530579905799814c15e6415e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1252 : K l903 l1037 131073 := page (size:=467) (bits:=0xbf8f9c72c63c03e51b243a69947e6651b243017a69017a69017947e6651f981be6403e51ba651f99946c05e9a9017947e69947e9a403ea6017a681bc2be642be6403ea6017a681be661cb18f0f700fa9805e81bc0ae640ae6681bc0ae640ae6403ea06f02b9902b99805e81bc0ae21f08b95902ba69a06f02b887c22e666902ba690f700faa6017a9a813e6403ea9805ea9aa90f700fa81bc2be642be66017a06f0af9887c13e650af813e6604f99a06f0af887c13e6413e6621f04f9904f990af813e6604f9900fa81bc2be642be69805e81bc2be21f99887e00799801e642be801e66801e6681bc2be21fa6815e6621fa05799a057990afa815e66a05781fe669) (by decide +kernel)
theorem c1253 : K l903 l1035 131073 := B (p:=149503) (by decide) c1251 c1252
theorem c1254 : K l903 l1035 65537 := W (by decide +kernel) c1253
theorem c1255 : K l903 l915 65537 := B (p:=131071) (by decide) c1250 c1254
theorem c1256 : K l903 l913 65537 := B (p:=94207) (by decide) c1099 c1255
theorem c1257 : K l903 l911 65537 := B (p:=74167) (by decide) c1098 c1256
theorem c1258 : K l903 l911 32769 := W (by decide +kernel) c1257
theorem c1259 : K l903 l909 32769 := B (p:=63487) (by decide) c1097 c1258
theorem c1260 : K l903 l907 32769 := B (p:=45631) (by decide) c1096 c1259
theorem c1261 : K l903 l907 16385 := W (by decide +kernel) c1260
theorem c1262 : K l903 l905 16385 := B (p:=26863) (by decide) c1095 c1261
theorem c1263 : K l903 l902 16385 := B (p:=18541) (by decide) c1094 c1262
theorem c1264 : K l903 l902 8193 := W (by decide +kernel) c1263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1265 : K l1040 l1038 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1266 : K l1043 l1041 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1267 : K l1045 l1044 65537 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1268 : K l1047 l1046 131073 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1269 : K l1049 l1048 262145 := page (size:=39) (bits:=0x3e037a0b3a0979981ce9a9809e0b3a097a6a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1270 : K l1042 l1050 262145 := page (size:=463) (bits:=0xf80de82cc1be6906f81cc22e508b9981ce6602782cc1be08b99a41be07308b9908b9981ce6982cc1be08b99a0979906f81cc22e9908ba60d79981ce9a6037017a0b306f822e0970079900799825c35c01e6401e6435c01e6401e66825c01e6401e641be07308b801e660d7007990079908b801e9a60d7007a69007a6981ce007a69801e9a9a0b306f822e097a6a60970d7a6a435ea6a6825ea9aa906f81cc22eaa60d7aaa90005e02782cc1be08b825c01e9a401ea6a60970d7007a6a401ea6a435c01ea6a401ea6a6825c01ea9aa401eaa6aa906f81cc22e007aa6aa60d7007aaa90082cc1be08b825c01ea9ece66a9ece9a95e6400) (by decide +kernel)
theorem c1271 : K l1042 l1048 262145 := B (p:=470947) (by decide) c1269 c1270
theorem c1272 : K l1042 l1048 131073 := W (by decide +kernel) c1271
theorem c1273 : K l1042 l1046 131073 := B (p:=262111) (by decide) c1268 c1272
theorem c1274 : K l1042 l1046 65537 := W (by decide +kernel) c1273
theorem c1275 : K l1042 l1044 65537 := B (p:=131071) (by decide) c1267 c1274
theorem c1276 : K l1042 l1041 65537 := B (p:=94207) (by decide) c1266 c1275
theorem c1277 : K l1042 l1041 32769 := W (by decide +kernel) c1276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1278 : K l1053 l1051 65537 := page (size:=256) (bits:=0x82fc0fe00f80de82cc1bc00e0cb825e34f9634f99825c51e9a451e9a6825e34f00b9900b998d3c02e6402e6400e0cb825e9a01399825c51e9a9147a9a9a097802e9a600ba9a906f00381cc32e8d3e66147a9a90cba34f804e6601399851ea9aa6073a34f00ba6900ba6a68d3c02ea13799a84de9a402eaa400381cc32ea013a69851eaaa4000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1279 : K l1056 l1054 131073 := page (size:=184) (bits:=0x83dc17c03ea0b306f813e097828e660a399825c18e9a418e9a604f825e0a39a60a3a69825c18e827e66a418e827e69aa41be07304fa0a3a69818e827e66a413e828ea6a6063a09fa15799a9aaa523806e9a601ba6981cc13e828eaa9000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1280 : K l1058 l1057 262145 := page (size:=175) (bits:=0xf80de82cc1be9a41be0739981ce69809e0b306fa6825e641be073a6981ce9a982cc1be825e66825e6906f81cea6a6073a9aa6037017a0b306fa097007a69007a69a097007a9a9007a9aa41be073801ea6a6007aa6aa40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1281 : K l1062 l1059 524289 := page (size:=266) (bits:=0x202782cc1be04f825e0a399828e66097063a69063a69813e097828e9a60a3a69825c18e827e66a418e827e9a6a906f81cc13e828e9a6063a09f99aa413e828ea6a6063a09fa15799aa6aa948e0c301ba6901ba69830c06e9a406e9a0cf9981cc13e828eaa9020b306f813e097828e9a60a3a6a6097063a09fa69aa418e827e855e66a6aa90) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1282 : K l1061 l1063 524289 := page (size:=460) (bits:=0x202782cc1be04f825c01e6401e6609706300799007990630079900799813e0970079900799825c18c01e6401e6418c01e6401e641be07304f801e66063007990079904f801e66063007990079a607304f801e60a399818c01e9a401e9a413e007828e660a399818c01e9a401e9a60b306f813e0970079900799825c18c01e6401e6418c01e6401e69813e097007828e660a399007828e660a399825c18c01e9a401e9a418c01e9a401e9a41be07304f801e0a399828e66063007a69007a6904f801e0a399828e66063007a69007a6a607304f801e0a39a60a3a69818c01e827e66827e6401ea6a413e007828e9a60a3a9a9818c01e827e9a6827e855e66a401eaa6aa9) (by decide +kernel)
theorem c1283 : K l1061 l1059 524289 := B (p:=1048573) (by decide) c1281 c1282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1284 : K l1060 l1064 524289 := page (size:=163) (bits:=0x17a0b306f813e6604f9906f81cc13e6413e6607304f9818c01e6401e6413e00799818c01e6401e6682cc1be04f825e660970639906399813e09799825c18e6418e641be07304fa60639904fa60639981cc13e9818e9a413e828e66063a69) (by decide +kernel)
theorem c1285 : K l1060 l1059 524289 := B (p:=1048447) (by decide) c1283 c1284
theorem c1286 : K l1060 l1059 262145 := W (by decide +kernel) c1285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1287 : K l1055 l1065 262145 := page (size:=93) (bits:=0x2037a0b306f9906f99809e0b306f9813e641be07304f9904f9981cc13e6413e660b306f813e6604f9906f81cc13e6413e6607304f9904f99) (by decide +kernel)
theorem c1288 : K l1055 l1059 262145 := B (p:=524287) (by decide) c1286 c1287
theorem c1289 : K l1055 l1057 262145 := B (p:=507901) (by decide) c1280 c1288
theorem c1290 : K l1055 l1057 131073 := W (by decide +kernel) c1289
theorem c1291 : K l1055 l1054 131073 := B (p:=262111) (by decide) c1279 c1290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1292 : K l1052 l1066 131073 := page (size:=340) (bits:=0x3f803e037a60279980dc05e82cc1be641be6682cc1be641be6405e02782cc1be641be660b306f9906f99809e0b306f9906f9982cc1be641be607399817c03ea0b306f9906f99805e82cc1be9a41be0739981ce600799a0b306fa09799a0979906f81ce9a6073a6a403ea0b306fa6906f81ce6607399805e82cc1be825c01e34f24b958d3e50078d3c92e66634f99a097007892e669007892e99a906f81ce0078d3c92e66634fa69801e34f24ba69a634fa6a6073801e24ba9a9aa137990) (by decide +kernel)
theorem c1293 : K l1052 l1054 131073 := B (p:=253951) (by decide) c1291 c1292
theorem c1294 : K l1052 l1054 65537 := W (by decide +kernel) c1293
theorem c1295 : K l1052 l1051 65537 := B (p:=131071) (by decide) c1278 c1294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1296 : K l1071 l1067 262145 := page (size:=110) (bits:=0xf705f00fa82cc00e04f9825c18e6418e6604f825e66097063990639900381cc13e9818e6413e9818e6607304fa60639904fa0a300b9900b99818e00b99802e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1297 : K l1073 l1072 262145 := page (size:=155) (bits:=0x5f00fa82cc1bc00e08b825c16e505b999822e09799825c35e6435e6400e825c16e6416e66825e641bc00e07308b816e660d79908b816e660d79981cc22e9835e6422e9835e600b9900381ce05b99816e9a6073a00b99a00b990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1298 : K l1076 l1074 262145 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1299 : K l1075 l1077 524289 := page (size:=480) (bits:=0xa0b306f003822c13e09705b9416e5825c16c18e6505b063990639904f9825c35c18e6418e6435c18e6418e6608b04f825e66097063990639904f825c35e6435e660970d706399063990d70639906399003813e09705b9905b99825c16c18e6418e6416c18e6418e6604f825e66097063990639906f00381cc22c13e05b99816c18e6418e6413e0d799835c18e6418e6422c13e05b99816c18e6418e6413e0d799835c18e6418e6607308b04fa60639904f835e660d7063990639908b04fa6063802e6600b9904f835e60a300b9900b99835c18e00b99802e6418e00b99802e6400e07304f816e6605b0639a418e6904f816e0a399828e6605b063a69063a6981cc13e828c02e6402e66063802e6600b9904fa0a300b9900b99818e00b99802e0839608399) (by decide +kernel)
theorem c1300 : K l1075 l1077 262145 := W (by decide +kernel) c1299
theorem c1301 : K l1075 l1074 262145 := B (p:=524287) (by decide) c1298 c1300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1302 : K l1082 l1078 2097153 := page (size:=342) (bits:=0xe07304f816e0a3804e9a9804ea6a60a3aa6aa605b063a09f013a157a9a9a15781ae830c06e9a406e9a6830c06e9a901ba9a981ae830c06e83be6683be98c4e6406e83be98c4e6683be98c4e66830c06e83be9bae66313a5e399a9a0efa6eba83f99aa6313a5e3a970e66a5c39ede667b799006e83be9baea0fe66a6313a5e3a970e66a5c39ede667b7990013aa8fbc30c06e25f99897e6406e25f99897e6430c06e25f99897e6406e25f99897e9a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1303 : K l1084 l1083 2097153 := page (size:=317) (bits:=0x81cc22c13e828c02e9a900ba9a9818e00b827e9a609fa6a600baa6a904f835e0a300ba9a900ba9aa60a300baa6aa402eaa6aa0a799835c18e00b827e855e9a9aa9827e855e829e0c301baa6a901baa6aa60c301baa9aaa406eaa900022c13e828c02ea9aa900baa9aa948c29e65b0c301b9901b99665b0c301b9901b990c301b9901b990a7996c30c06e6406e6430c06e6406e6665b0c301b9901b990c301b9901b990) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1304 : K l1081 l1085 2097153 := page (size:=325) (bits:=0x81cc22c13e05b828e01399804e660a3a69816c18e827c04e6404e66804e6418e827e66a413e0d7828e01399804e660a3804e6601399835c18e827c04e6404e66804e9a418e827c04e9a404e9a6804e9a422c13e05b828e01399804e660a3a9a9816c18e827c04e9a404e9a6804ea6a418e827e855e66a6aa904f835e0a3804e9a6013a69828e013a9a9804ea6a60d7063a09f013a157a69a15781ae6606b99013aa6a06b948e66523990) (by decide +kernel)
theorem c1305 : K l1081 l1083 2097153 := B (p:=4194271) (by decide) c1303 c1304
theorem c1306 : K l1081 l1078 2097153 := B (p:=2620927) (by decide) c1302 c1305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1307 : K l1087 l1086 2097153 := page (size:=307) (bits:=0xe04f825c16e0a39804e660a39a416e0a3804e6601399828e9a609705b063a09f0139901399a01399063a09f99a905b063a09f0139901399a0139a418e827e66a9813e097828c02e9a402e9a9828c02ea6a402ea6a6097063802e09fa69827e9a600ba9a9ece6418e00b827e855e66a609fa1579a6a9802eaa6aa0a7830c06e30f57f9998c3d5fe66406e30f57f9998c3d5fe6660c301b95fe6657f9901b95fe6657f99) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1308 : K l1080 l1088 2097153 := page (size:=359) (bits:=0xe08b04f825c16e0a399828e6416e0a399828e6609705b063a69063a6905b063a69063a6904f825c35e0a399828e6435e0a399828e660970d7063a69063a690d7063a69063a6804e6608b04f825e0a300b9900b99828c02e6402e66097063802e6600ba69063802e09f99827e6600ba6904f825c35e0a300b9900b99828c02e6402e690d7828c02e9a402e9a60a300ba6900ba69825c35c18e00b827e6609f99802e9a418e00b827e6609f99802e9a435c18e00b827e6609f99802e9a418e00b827e6609f9a600ba9a9) (by decide +kernel)
theorem c1309 : K l1080 l1086 2097153 := B (p:=2620927) (by decide) c1307 c1308
theorem c1310 : K l1080 l1078 2097153 := B (p:=2373247) (by decide) c1306 c1309
theorem c1311 : K l1080 l1078 1048577 := W (by decide +kernel) c1310
theorem c1312 : K l1080 l1078 524289 := W (by decide +kernel) c1311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1313 : K l1091 l1089 2097153 := page (size:=246) (bits:=0x381cc13e05b0079828e6401e6605b063007a69007a69063007a69007a6904f816c01e0a399828e6401e0a399828e6605b063007a69007a69063007a69007a6981cc13e007828c02e6402e660a300b9900b99818c01e00b99802e6401e00b99802e6413e007828c02e6402e660a300b9900b9a6063007802e09f99827e6600b827e6609f99007802e9a600ba69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1314 : K l1090 l1092 2097153 := page (size:=426) (bits:=0xe07308b04f816c01e6401e6605b0630079900799063007990079904f835c01e6401e660d70630079900799063007990079908b04f816c01e6401e6605b063007990079a418c01e6401e6904f835c01e6401e660d70630079a401e9a418c01e9a401e9a607308b04f801e660630079802e6401e00b99802e6413e0d70079900799835c18c01e600b99007802e6600b99063007802e6600b99007802e6600b9908b04f801e0a300b9900b99828c02e6402e66063007802e6600b99007802e6600b9904f835c01e0a300b9900b99828c02e6402e6401e0a300b9900b99828c02e6402e660d7063007802e6600b99007802e6600b99063007802e6600b99007802e6600b99) (by decide +kernel)
theorem c1315 : K l1090 l1089 2097153 := B (p:=2620927) (by decide) c1313 c1314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1316 : K l1079 l1093 2097153 := page (size:=395) (bits:=0x1bc00e08b04f825c16c01e6401e6416c01e6401e6609705b0630079900799063007990079905b0630079900799063007990079904f825c35c01e6401e6435c01e6401e660970d7063007990079906300799007990d706300799007990630079900799822c13e0970079900799825c18c01e6401e6418c01e6401e6413e0970d700799007990d70079900799825c35c18c01e6401e6418c01e6401e6435c18c01e6401e6418c01e6401e6400e04f825c16c01e6401e6416c01e6401e6609705b0630079900799063007990079905b06300799007990630079900799813e0970079900799825c18c01e6401e600b99063007802e6600b99007802e6600b99) (by decide +kernel)
theorem c1317 : K l1079 l1089 2097153 := B (p:=2373247) (by decide) c1315 c1316
theorem c1318 : K l1079 l1089 1048577 := W (by decide +kernel) c1317
theorem c1319 : K l1079 l1089 524289 := W (by decide +kernel) c1318
theorem c1320 : K l1079 l1078 524289 := B (p:=1048573) (by decide) c1312 c1319
theorem c1321 : K l1079 l1078 262145 := W (by decide +kernel) c1320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1322 : K l1070 l1094 262145 := page (size:=110) (bits:=0x2a0b306f003822c13e65822c13e65003813e6604f9906f00381cc22c13e6413e6422c13e6413e6607308b04f9904f9908b04f9904f9900381cc13e6413e6607304f9904f99) (by decide +kernel)
theorem c1323 : K l1070 l1078 262145 := B (p:=524287) (by decide) c1321 c1322
theorem c1324 : K l1070 l1074 262145 := B (p:=524221) (by decide) c1301 c1323
theorem c1325 : K l1070 l1072 262145 := B (p:=507901) (by decide) c1297 c1324
theorem c1326 : K l1070 l1067 262145 := B (p:=470947) (by decide) c1296 c1325
theorem c1327 : K l1070 l1067 131073 := W (by decide +kernel) c1326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1328 : K l1097 l1095 262145 := page (size:=443) (bits:=0xf80de82cc00e6900381ce6607399809e0b3003a6900381ce660739982cc00e9a400e0739a6073a6980dc05e82cc00e825c01e6401e66825c01e6401e6400e073801e660079a6073801e600b99801e00b99802e6682cc00e825e9a6825e00ba69802e9a400e073a804e69a804ea9a81ae52399948e66073a00baaa0c301b9901b990017809e0b3003a097007a69007a69a097007802e9a600ba69007802e9a600ba6a400e073801e804e69a013a69801e804ea9a81ae52399948e6481ce007802eaa806e64082cc00e825c01e804e9a6804e9a7b399007a013a9a9a013aa9a81ae806e66806e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1329 : K l1101 l1098 524289 := page (size:=325) (bits:=0x809e0b3003813e09799825c18e6418e6604f825e66097063990639900381cc13e9818e6413e9818e9a607304fa6063802e6600b9904fa0a300b9900b99818e00b99802e660b3003813e09799825c18e6418e69813e0979828c02e6402e66097063802e6600b99063802e6600b9900381cc13e828e66063a6904fa0a399818e827c04e6404e66804e6607304fa0a300b9900b99818e00b827e6609f99802e9a413e828c02e9a402e9a6063802e09fa69827e9a600ba9a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1330 : K l1100 l1102 524289 := page (size:=194) (bits:=0x809e0b3003813e6604f9900381cc13e6413e6063007990079981cc13e6063007990079904f801e66063007990079982cc00e04f99813e60970630079900799063007990079900381cc13e00799818c01e6401e6413e00799818c01e6401e6607304f801e66063007990079904f801e660630079900799) (by decide +kernel)
theorem c1331 : K l1100 l1098 524289 := B (p:=1048573) (by decide) c1329 c1330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1332 : K l1099 l1103 524289 := page (size:=96) (bits:=0x17a0b3003813e6604f9900381cc13e6413e6607304f9904f99a0b3003813e6604f9900381cc13e6413e60639981cc13e60639904fa606399) (by decide +kernel)
theorem c1333 : K l1099 l1098 524289 := B (p:=1048447) (by decide) c1331 c1332
theorem c1334 : K l1099 l1098 262145 := W (by decide +kernel) c1333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1335 : K l1096 l1104 262145 := page (size:=41) (bits:=0x80de82cc00e6400e6602782cc00e6400e660b30039900399) (by decide +kernel)
theorem c1336 : K l1096 l1098 262145 := B (p:=524287) (by decide) c1334 c1335
theorem c1337 : K l1096 l1095 262145 := B (p:=507901) (by decide) c1328 c1336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1338 : K l1109 l1105 524289 := page (size:=409) (bits:=0x809e0b306f003822e09705b9905b99825c35e6435e6608b825e660970d7990d799003a09705b9905b99a0979906f00381cc22e05b99835e6422e05b99835e6607308ba60d79908ba00b99835e00b99802e6400e073816e99816e9a6073a00b99a00b9982cc1bc00e08b825c16e6416e660970d7990d799822e0979802e660970d79802e6435e00b99802e6400e825c16e9a416e9a6825e00b99802e641bc00e07308b816e9a60d7a6908b816e9a60d7a6981cc22e802e660d7802e6600b9a422e802e9a60d7802e9a600ba6900381ce05ba69816e804e66a6073a00ba69a00baa6a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1339 : K l1108 l1110 524289 := page (size:=314) (bits:=0x809e0b306f003822e6608b99003a6906f00381cc22e6422e6607308b801e66422e00799835c01e6401e6400e073816c01e65816c01e6401e66073801e660079982cc1bc00e08b99822e09700799007999003a09705b007990079905b0079900799a097007990079906f00381cc22e05b0079900799835c01e6401e6422e05b0079900799835c01e6401e6607308b801e660d7007990079908b801e660d7007990079900381ce05b0079900799816c01e6401e66073801e66007802e6600b99) (by decide +kernel)
theorem c1340 : K l1108 l1105 524289 := B (p:=1048573) (by decide) c1338 c1339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1341 : K l1107 l1111 524289 := page (size:=142) (bits:=0x17a0b306f003822e6608b99003a6906f00381cc22e6422e6607308b9908b9900381ce6607399a0b306f003822e6608b99003a6906f00381cc22e6422e6607308ba6422e9835e6400e073816e5816e66073a69) (by decide +kernel)
theorem c1342 : K l1107 l1105 524289 := B (p:=1048447) (by decide) c1340 c1341
theorem c1343 : K l1107 l1105 262145 := W (by decide +kernel) c1342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1344 : K l1106 l1112 262145 := page (size:=107) (bits:=0x2037a0b306f003990039906f0039900399809e0b306f003990039906f00399003981ce660b306f003990039a41bc00e07308b9422e581cc22e508b9900381ce6607399) (by decide +kernel)
theorem c1345 : K l1106 l1105 262145 := B (p:=524287) (by decide) c1343 c1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1346 : K l1115 l1113 524289 := page (size:=416) (bits:=0x5e02782cc1bc00e6400e604f9906f003981cc22c13e6508b04f9904f9900381cc13e6413e6607304f9904f9982cc1bc00e08b04f99608b04f99400e04f99813e641bc00e07308b04f9904f9908b04f9904f9981cc22c13e6413e6422c13e6413e6400e07304f9904f9981cc13e6413e6602782cc1bc00e08b04f9904f99822c13e6413e6400e04f99813e641bc00e07308b04f9904f9908b04f9904f9981cc22c13e6413e6422c13e6413e6400e07304f9904f9981cc13e6413e660b306f003822c13e6413e6608b04f9904f99003813e6604f9906f00381cc22c13e6413e6422c13e6413e6607308b04f9904f9908b04f9904f9900381cc13e6413e6607304f9904fa606399) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1347 : K l1114 l1116 524289 := page (size:=93) (bits:=0x5e82cc1bc00e6400e641bc00e6400e6682cc1bc00e6400e604f9906f003981cc22c13e6508b04f9904f9900381cc13e6413e6607304f9904f99) (by decide +kernel)
theorem c1348 : K l1114 l1113 524289 := B (p:=1048447) (by decide) c1346 c1347
theorem c1349 : K l1114 l1113 262145 := W (by decide +kernel) c1348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1350 : K l1069 l1117 262145 := page (size:=77) (bits:=0x80de82cc1bc00e6400e641bc00e6400e6602782cc1bc00e6400e641bc00e6400e660b306f003990039906f0039900399) (by decide +kernel)
theorem c1351 : K l1069 l1113 262145 := B (p:=524287) (by decide) c1349 c1350
theorem c1352 : K l1069 l1105 262145 := B (p:=507901) (by decide) c1345 c1351
theorem c1353 : K l1069 l1095 262145 := B (p:=470947) (by decide) c1337 c1352
theorem c1354 : K l1069 l1095 131073 := W (by decide +kernel) c1353
theorem c1355 : K l1069 l1067 131073 := B (p:=262111) (by decide) c1327 c1354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1356 : K l1120 l1118 262145 := page (size:=364) (bits:=0x5f00fa82cc00e6400e66017a0b3003832e5a400e0730cb990cb9981ce6682cc00e0cb99a400e0730cb990cb9981ce6900fa82cc00e6400e0730cb9432e581ce66017a0b3003832e09700799007999a097007990079900381cc32e00799851c01e6401e6432e00799851c01e6401e66073801e66007902c92c02e65640b00b99682cc00e0cb825e40b99902e66097147a69147a69a097902c02e6402e6640b00b9900b9900381cc32e902e01399804e66147a9a90cba40b804e9a6013a69851eaa6aa981ce902c02ea6a402ea6a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1357 : K l1122 l1121 262145 := page (size:=447) (bits:=0x3e243a0b306f003990039906f0039900399a0b306f003990039906f0039900399890c05e82cc1bc00e08b0cb990cb9608b99003832e66906f00381cc22c32e6432e6422c32e6432e6607308b9908b9900381cc32e6432e6607399a0b306f003822c32e6432e6608b99003832e66906f00381cc22c32e6432e6422c32e6432e6607308b9908ba6400e0730cb990cb816e661479981ce9a405e82cc1bc00e9a400e9a41bc00e0739981ce00799801e6400e073801e660079981ce00799801e6682cc1bc00e825e66825e6400e825e66825e62e300b9900b9906f00381ce9a6073a2e300b9900b99a2e300b9900b9900381ce8b8e668b8e66073a2e300b9900b99a2e300ba6900ba69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1358 : K l1119 l1123 262145 := page (size:=189) (bits:=0x3e243a682cc1bc00e6400e641bc00e6400e66243017a0b306f003990039906f0039900399a0b306f003990039a41bc00e607308b9422e500381cc32e50cb9981ce6405e82cc1bc00e6400e641bc00e60739900381ce6607399a0b306f003a69003a6906f00381ce660739900381ce6607399) (by decide +kernel)
theorem c1359 : K l1119 l1121 262145 := B (p:=524221) (by decide) c1357 c1358
theorem c1360 : K l1119 l1118 262145 := B (p:=470947) (by decide) c1356 c1359
theorem c1361 : K l1119 l1118 131073 := W (by decide +kernel) c1360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1362 : K l1068 l1124 131073 := page (size:=339) (bits:=0x218f00f890c0de9809e640de9809e66243037017a69017809e60b306f003990039906f0039900399809e0b306f003990039906f003990039982cc1bc00e6400e641bc00e6400e640dc05e9a0b306f003990039906f0039900399017809e0b306f003990039906f003990039982cc1bc00e6400e641bc00e6400e6602782cc1bc00e6400e641bc00e6400e660b306f003990039906f003990039900f80de9809e66037017a0b30039900399a0b30039900399017809e0b3003990039982cc00e6400e6602782cc00e6400e660b30039900399) (by decide +kernel)
theorem c1363 : K l1068 l1118 131073 := B (p:=262111) (by decide) c1361 c1362
theorem c1364 : K l1068 l1067 131073 := B (p:=253951) (by decide) c1355 c1363
theorem c1365 : K l1068 l1067 65537 := W (by decide +kernel) c1364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1366 : K l1126 l1125 131073 := page (size:=344) (bits:=0xfe18f0f700f80de66037017a69017809e660279900f80de9809e66037017a69017809e66027990f700f80de66037017a69017809e660279900f80de9809e66037017a69017809e6602799863c3dc17c03ea6017a6900fa9805e82cc1be641be6682cc1be641be6417c03ea6017a0b306f9906f99a0b306f9906f9900fa9805e82cc1be641be6682cc1be641be643dc17c03ea6017a682ce6403ea6017a0b399a0b39905f00fa9805e82ce6682ce6403ea0b399805e82ce607399a0b3a607399) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1367 : K l1039 l1127 131073 := page (size:=138) (bits:=0x3f863c03e2430379903799890c0dc05e6405e640dc05e6405e6403e0379980dc05e6405e602799863c17c03e24399890c05e9a405e9a403e24399890c05e9a405e9a417c03e9805e9a403ea6017a69) (by decide +kernel)
theorem c1368 : K l1039 l1125 131073 := B (p:=253951) (by decide) c1366 c1367
theorem c1369 : K l1039 l1125 65537 := W (by decide +kernel) c1368
theorem c1370 : K l1039 l1067 65537 := B (p:=131071) (by decide) c1365 c1369
theorem c1371 : K l1039 l1051 65537 := B (p:=94207) (by decide) c1295 c1370
theorem c1372 : K l1039 l1051 32769 := W (by decide +kernel) c1371
theorem c1373 : K l1039 l1041 32769 := B (p:=63487) (by decide) c1277 c1372
theorem c1374 : K l1039 l1038 32769 := B (p:=45631) (by decide) c1265 c1373
theorem c1375 : K l1039 l1038 16385 := W (by decide +kernel) c1374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1376 : K l1129 l1128 16385 := page (size:=431) (bits:=0x20f3808e0bf03f803e6605f00f9805e6403e60179903f83dc03e6037017990179900f980dc05e6405e660f705f00f9805e6403e9805e6417c03e9805e6403e9805e660bf03f803e0379980dc05e6405e6605f00fa60179900fa60179903f83dc03e0379980dc05e6405e6403e0379980dc05e6405e660f705f00fa60179900fa6017a6905f00fa6017a6900fa6017a69808e03f803e0379980dc05e6405e6605f00fa6017a6900fa6017a6980fe00f80de9809e66037017a69017809e66027981bc00e6400e6605f00fa9805e81bc00e6400e6681bc00e6400e6403ea06f0039900399805e81bc00e6400e69a06f003887e6621f99003a69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1377 : K l1131 l1130 32769 := page (size:=152) (bits:=0x8afc08e0b703f803e6605f00f9900f9903f803e6605f00f9900f9982dc0fe00f99817c03e6403e640fe00f99817c03e60179900f9805e6408e03f803e6605f00f9900f9980fe00f980dc05e6405e6605f00fa60179900fa601799) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1378 : K l1134 l1132 65537 := page (size:=168) (bits:=0x2ac08e03f863c03e6403e6618f05f00f9900f9905f00f9900f9980fe18f00f9900f99863c17c03e60179900f9805e6417c03e60179900f9805e6408e03f803e6605f00f9805e6403e60179980fe00f80de660370179901799817c03e9805e6403e9805e69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1379 : K l1133 l1135 65537 := page (size:=322) (bits:=0xab02382dc0fe1cb18f00f995872c63c17c03e6403e6417c03e6403e6417c03e6403e640fe18f00f9900f99863c17c03e6403e6417c03e6403e660b703f872c63c03e6403e6403e661cb18f05f00f9900f9905f00f9900f9905f00f9900f9903f863c03e6403e6618f05f00f9805e6403e60179905f00f9900f9805e6408e0b703f803e6605f00f9900f9903f803e6605f00f9900f9805e660b703f803e60370179901799817c03e60179900fa60179903f803e0379980dc05e6405e6605f00fa60179900fa601799) (by decide +kernel)
theorem c1380 : K l1133 l1132 65537 := B (p:=74167) (by decide) c1378 c1379
theorem c1381 : K l1133 l1132 32769 := W (by decide +kernel) c1380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1382 : K l1137 l1136 65537 := page (size:=298) (bits:=0x2ac08e0bf03f9903f9863c3dc17c03e6403e6417c03e6403e6582fc0fe18f00f9900f99863c17c03e6403e6417c03e6403e640fe18f0f700f9900f990f700f9900f99863c3dc17c03e6403e6417c03e6403e643dc17c03e6403e6417c03e6403e6408e0bf03f803e6605f00f9900f9903f83dc03e6403e660f705f00f9900f9905f00f9900f9982fc0fe00f99817c03e6403e60179903f83dc03e6403e6037017990179983dc17c03e60179900f9805e6417c03e60179900fa601799) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1383 : K l1139 l1138 65537 := page (size:=241) (bits:=0x2382dc2fc0fe605f00f9900f9903f83dc03e6403e660f705f00f9900f9905f00f9900f990bf03f803e6605f00f9900f9903f83dc03e6403e660f705f00f9900f9905f00f9900f9982dc2fc0fe00f99817c03e6403e640fe0f700f9900f9983dc17c03e6403e6417c03e6403e642fc0fe00f99817c03e6403e640fe0f700f9900f9983dc17c03e6403e60179905f00f9805e6403e601799) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1384 : K l900 l1140 65537 := page (size:=337) (bits:=0x8e0b70bf03f9903f990bf03f9903f9863c3dc17c03e6403e6417c03e6403e6582dc2fc0fe3e71cb18f00f99563e71cb18f05f00f9900f9905f00f9900f9905f00f9900f9940fe1cb18f0f700f9900f990f700f9900f990f700f9900f99872c63c3dc17c03e6403e6417c03e6403e643dc17c03e6403e6417c03e6403e643dc17c03e6403e6417c03e6403e642fc0fe3e718f00f9900f9963e718f05f00f9900f9905f00f9900f9905f00f9900f9903f863c3dc03e6403e643dc03e6403e6618f0f705f00f9900f9905f00f9900f990f705f00f9900f9905f00f9900f99) (by decide +kernel)
theorem c1385 : K l900 l1138 65537 := B (p:=94207) (by decide) c1383 c1384
theorem c1386 : K l900 l1136 65537 := B (p:=74167) (by decide) c1382 c1385
theorem c1387 : K l900 l1136 32769 := W (by decide +kernel) c1386
theorem c1388 : K l900 l1132 32769 := B (p:=63487) (by decide) c1381 c1387
theorem c1389 : K l900 l1130 32769 := B (p:=45631) (by decide) c1377 c1388
theorem c1390 : K l900 l1130 16385 := W (by decide +kernel) c1389
theorem c1391 : K l900 l1128 16385 := B (p:=26863) (by decide) c1376 c1390
theorem c1392 : K l900 l1038 16385 := B (p:=18541) (by decide) c1375 c1391
theorem c1393 : K l900 l1038 8193 := W (by decide +kernel) c1392
theorem c1394 : K l900 l902 8193 := B (p:=16381) (by decide) c1264 c1393
theorem c1395 : K l900 l899 8193 := B (p:=9343) (by decide) c1093 c1394
theorem c1396 : K l900 l899 4097 := W (by decide +kernel) c1395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1397 : K l897 l1141 4097 := page (size:=171) (bits:=0x869e2272c386ec3ce2bf0ab02399023990ab02399023998afc2ac08e6408e642ac08e6408e662bf0239960f3808e660239986ec3ce0ab023990239982ac08e6408e6602399a1bb0f382ac08e0bf9982fe6408e0bf9982fe660ab023a69023a6803e66023a69) (by decide +kernel)
theorem c1398 : K l897 l899 4097 := B (p:=8191) (by decide) c1396 c1397
theorem c1399 : K l897 l896 4097 := B (p:=7873) (by decide) c1092 c1398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1400 : K l1144 l1142 4097 := page (size:=68) (bits:=0x4ba13e8dee0ab0239a408e6982ac08e69023a69a37b82ac08e803ea6017a4df99a4df9900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1401 : K l1148 l1145 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1402 : K l1150 l1149 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1403 : K l1152 l1151 32769 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1404 : K l1154 l1153 65537 := page (size:=296) (bits:=0x2382fc0fe00f938c0deaa6027aa18b2df8eae18384dea96e3eb50b01b960c56c0be66456c0be66658315b02f9833e66456c0be60cf99901b960d2be652be665834af833e660cf994af9833e6542c06e15b02f999856c0be0cf99833e66901b92be60cf9992be0cf99833e66a5f3eb01ba6833e6406e833e66833e64fac06e833e66833e6406e833e66833e3a7998e9e66a3eb50b01b856c0be0cfa9aa60cfaa39399aaa6aa4000000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1405 : K l1157 l1155 131073 := page (size:=225) (bits:=0x3f83dc03e037a02b003813e05b828c10e013860ea7bba48cface3c06e47b47725f02f9902f999991ed1dc97c0be640be666406e47b47702f99591ed1dc0be6664e3c06e47725f02f9902f99991dc97c0be640be66406e47702f99991dc0be664face3c06e02f9980be6406e02f9980be64e3c06e02f9980be6901b80be6602f9a638f01ba6901ba69000000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1406 : K l1159 l1158 131073 := page (size:=240) (bits:=0x23e705f00f938c90e80ac00e2470cb816e2df04340f804e183990fc4de65860e43f13799643f137999804e9a6fb9940fa18390fc4de6590fc4de666a6fb99804e183a69860e9a62dfa18384de9a6137a69a183aa6a806e9a6147a860ea7bb8fadbbc06e47b7bf02f99591edefc0be666406e9a5bbc06e7bf02f9999efc0be66406e9a601ba6900000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1407 : K l1161 l1160 262145 := page (size:=30) (bits:=0xf80de800ea6a6027800ea804e640) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1408 : K l1164 l1162 524289 := page (size:=136) (bits:=0xdc05e80ac00e816c01e04399810e6401e9a6801e00ba69802e9a400e801e053804e6601399814e01399804e69a007814c02ea9aa402eaa6aa0a7806e6601b99814c02eaa900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1409 : K l1166 l1165 524289 := page (size:=69) (bits:=0x37017a003a0078b8c10e6410e662e30439904399a0078b8c02e9a402e9a62e300ba6900ba690) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1410 : K l1169 l1167 524289 := page (size:=382) (bits:=0x202780ac00e2470cb816e2df04340f8eac04e18390fc4de6590fc4de66618390fc4de66643f137999013860e9a6183a69804e9bee669bee6503e3ab860e43f13799990fc4de666183a69a9bee66013860e9a6183a698b7e3ab860e137a6984de9a6183a9aa6860ea9aa0c301ba6901ba6833e66147a860ea7bb8fadbbc30c06e47b15b02f999991ec56c0be666406e47b15b02f999991ec56c0be666430c06e9a406e9a5bbc30c06e15b02f999856c0be66406e15b02f999856c0be0cf99833e66430c06e9a406e9a0cf99830c06e9a406e9a0cf99000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1411 : K l1173 l1170 2097153 := page (size:=331) (bits:=0xa007814c92c02e860e13797ce66a613797ce9a6a6860e13797ce0a78fac06e58388be6622f99960e22f9988be6406e88be6688be7c33a7993a7998e9e663eb01b960e22f9a622f9a658388be7c399a622fa6901ba22f9f0ce9e64e9e663a799a22f9f0ce9e9a4e9e9a63a7a69829e3eb01ba22fa69a22fa9aa406e88be3a7a9a98e9ea9aa923eb01ba22faaa40000ba183aa3eb01ba22f99a22fa6901ba22f8e9e663a799a22f8e9e9a63a7a6900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1412 : K l1172 l1174 2097153 := page (size:=158) (bits:=0x832e007814c92e01399804e6492e013860e6618399804e18399860e66053804e18399860e66013860e6618399851c01e053a18399a1839a6053a183a69a183a9a9007814e860e9a6860ea6a6053a183a9aa4) (by decide +kernel)
theorem c1413 : K l1172 l1170 2097153 := B (p:=4194271) (by decide) c1411 c1412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1414 : K l1171 l1175 2097153 := page (size:=186) (bits:=0xe2470cb816c01e2df24b04340f9940f990439998b7c10d03e6503e66401e2df24b9998b7e99851c01e9a9007a9a9801e9a01399891e0078b7c92d03c02e9a402e9a402e9a402e9a62df40f00ba6900ba6900ba69801e00ba18399a18399802e860e66860e69) (by decide +kernel)
theorem c1415 : K l1171 l1170 2097153 := B (p:=2991103) (by decide) c1413 c1414
theorem c1416 : K l1171 l1170 1048577 := W (by decide +kernel) c1415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1417 : K l1168 l1176 1048577 := page (size:=221) (bits:=0x80ac00e2470cb816c01e62df04340f95401e62df961470079a401e9a600799891e0078b7c92d03c02e6402e6402e6402e662df40f00b9900b9900b99801e00b99802e6400e0cb801e05324b9924b99814e66147007814e6605399007814e6605399a007814c92c02e6402e6492c02e3ab963ab9402e69814c02e3ab963ab9900b8eae663ab99) (by decide +kernel)
theorem c1418 : K l1168 l1170 1048577 := B (p:=2096893) (by decide) c1416 c1417
theorem c1419 : K l1168 l1170 524289 := W (by decide +kernel) c1418
theorem c1420 : K l1168 l1167 524289 := B (p:=1048573) (by decide) c1410 c1419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1421 : K l1163 l1177 524289 := page (size:=159) (bits:=0x17a02b003891c32e05b00799666247801e6600799003832e00799851c01e6401e66801e6680ac00e2470cb816e661479a69891ea98cb7d03c02e6402e6402e6402e66802e6400e0cba05399851e05399814e66a05300b9900ba69) (by decide +kernel)
theorem c1422 : K l1163 l1167 524289 := B (p:=1048447) (by decide) c1420 c1421
theorem c1423 : K l1163 l1165 524289 := B (p:=730111) (by decide) c1409 c1422
theorem c1424 : K l1163 l1162 524289 := B (p:=723973) (by decide) c1408 c1423
theorem c1425 : K l1163 l1162 262145 := W (by decide +kernel) c1424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1426 : K l1156 l1178 262145 := page (size:=185) (bits:=0x938c90c0de80ac00e62479400e6602780ac00e2470cb999891e6400e0cb99a602b003891c32e66624799003832e669037a003a69809e003a9a9800ea6a40de80ac00e9a400e9a602780ac00e816e5a9003a9a980ac00e816e66a400ea6a05300b9900b99) (by decide +kernel)
theorem c1427 : K l1156 l1162 262145 := B (p:=524287) (by decide) c1425 c1426
theorem c1428 : K l1156 l1160 262145 := B (p:=362203) (by decide) c1407 c1427
theorem c1429 : K l1156 l1160 131073 := W (by decide +kernel) c1428
theorem c1430 : K l1156 l1158 131073 := B (p:=262111) (by decide) c1406 c1429
theorem c1431 : K l1156 l1155 131073 := B (p:=253951) (by decide) c1405 c1430
theorem c1432 : K l1156 l1155 65537 := W (by decide +kernel) c1431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1433 : K l1180 l1179 131073 := page (size:=437) (bits:=0x3f83dc03e037a6027980ae580dc05e80ae6680ae6405e02780ae6602b99809e02b9980ae04f99813e6403e037a02b99809e02b9980ae66037017a02ba6680ae9a405e02780ae9a602ba69809e02ba9a980aea6a60f705f00fa80ae66017a02b813e60630079900799813e00799818c01e6401e6680ae04fa6063a69813e814c28e6428e66063814e660539a403ea02b813e6604f99805e80ae04f801e0a3820e183a9eee9233eb25b01b91ed1dc0be666647b47702f999901ba6925b01b91dc0be66647702fa99e5a6406e9a93eb25b01b80be6602f9a406e9a496c06e02f9980be9a406e9a9806e9a9000017c03ea02ba690) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1434 : K l1147 l1181 131073 := page (size:=330) (bits:=0x3f8f9c03e4e3243037a602799037a602799037a602799938c90c0dc05e9a405e02799809e602b940dc05e9a405e02799809e9a40dc05e9a405e02799809e02b9602b9900f80de9809e66037017a69017809e69809e9a63e705f00f938c90e9a69938c90c05e80ae6680ae6405ea6a405e80ae6680ae6403e4e3243a02b99a9a02b99938c90c05e80ae6680ae24799a405ea9aa9017a02ba69a02ba9a905f00fa9805ea6a900faa6017aa00799aaa9) (by decide +kernel)
theorem c1435 : K l1147 l1179 131073 := B (p:=253951) (by decide) c1433 c1434
theorem c1436 : K l1147 l1179 65537 := W (by decide +kernel) c1435
theorem c1437 : K l1147 l1155 65537 := B (p:=131071) (by decide) c1432 c1436
theorem c1438 : K l1147 l1153 65537 := B (p:=94207) (by decide) c1404 c1437
theorem c1439 : K l1147 l1153 32769 := W (by decide +kernel) c1438
theorem c1440 : K l1147 l1151 32769 := B (p:=63487) (by decide) c1403 c1439
theorem c1441 : K l1147 l1149 32769 := B (p:=45631) (by decide) c1402 c1440
theorem c1442 : K l1147 l1149 16385 := W (by decide +kernel) c1441
theorem c1443 : K l1147 l1149 8193 := W (by decide +kernel) c1442
theorem c1444 : K l1147 l1145 8193 := B (p:=16381) (by decide) c1401 c1443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1445 : K l1184 l1182 32769 := page (size:=149) (bits:=0x808e803e22399888c05e9a405e32b998cae66803e223a003998cae00399800e66223017a00399a003939e664e7990178cae003939e664e799800e4e799939e6632b800e4e799939e66003939e9a64e7a69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1446 : K l1189 l1185 262145 := page (size:=288) (bits:=0x2223017a003a007862c10c15e52707f01394ae594ae6404e690139a652701394ae6652b99013a69057a9a905788ec04e9a404e9a623b013a69013a69862c10c15e52707f01394ae6652b99013a69013a69949c04e52b9994ae6404e9a415ea6a415e23b013a69013a6988ec04e9a9013a9a9a007862c15c02e52707f94ae927a9a9aa01b99aa806e9a6a49ea01ba4ae6692b99a806ea9aa9000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1447 : K l1188 l1190 262145 := page (size:=302) (bits:=0x2223a003a698cae003aa4bc62c10c15e6415e6415e6462c10c15e6415e6415e66a92f18b05700b9900b9905700b9900b9918b05700b9900b9905700b9900b99800ea18b043057997d49c1fc04e9a404e9a404e9a549c1fc04e9a404e9a404e9a665f527013a6a404e9a9527013a9a9013a9a9057997e9a665fa9a9057997c8ec04e9a9013a9a923b013a9a9013a9a9997c8ec04ea6a404ea6a48ec04ea6a404ea9a81ae64) (by decide +kernel)
theorem c1448 : K l1188 l1185 262145 := B (p:=524287) (by decide) c1446 c1447
theorem c1449 : K l1188 l1185 131073 := W (by decide +kernel) c1448
theorem c1450 : K l1188 l1185 65537 := W (by decide +kernel) c1449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1451 : K l1187 l1191 65537 := page (size:=41) (bits:=0x2803e223a632b99888c05e9a90178cae9a632ba69) (by decide +kernel)
theorem c1452 : K l1187 l1185 65537 := B (p:=131071) (by decide) c1450 c1451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1453 : K l1186 l1192 65537 := page (size:=68) (bits:=0x8e803e22399888c05e6405e66803e223a632b99888c05e9a405e32b998cae602b0039900399) (by decide +kernel)
theorem c1454 : K l1186 l1185 65537 := B (p:=94207) (by decide) c1452 c1453
theorem c1455 : K l1186 l1185 32769 := W (by decide +kernel) c1454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1456 : K l1183 l1193 32769 := page (size:=318) (bits:=0x82ac08e0bf8f9c03e6403e660f700f9888c05e6405e6403e6223017990179982fe3e700f890c88e65890c88c05e6405e6488c05e6405e6403e6223017990179983dc03e22399888c05e6405e6403e22399888c05e6405e6408e0bf803e22399888c05e6405e660f700f888e66223017990179900f888e66223017990179982fe00f888e66223017a690178cae6632b9983dc03e223a632b99888c05e9a405e32b998cae6403e223a632b99888c05e9a405e32b9800e6632b800e6600399) (by decide +kernel)
theorem c1457 : K l1183 l1185 32769 := B (p:=63487) (by decide) c1455 c1456
theorem c1458 : K l1183 l1182 32769 := B (p:=45631) (by decide) c1445 c1457
theorem c1459 : K l1183 l1182 16385 := W (by decide +kernel) c1458
theorem c1460 : K l1183 l1182 8193 := W (by decide +kernel) c1459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1461 : K l1146 l1194 8193 := page (size:=108) (bits:=0xa1bb0f382ac08e0bf03f9903f9982fc0fe640fe6408e0bf03f9903f9982fc0fe640fe660ab02380fe6603f9902380fe6603f9817c03e6403e6602380fe6603f99) (by decide +kernel)
theorem c1462 : K l1146 l1182 8193 := B (p:=16381) (by decide) c1460 c1461
theorem c1463 : K l1146 l1145 8193 := B (p:=11677) (by decide) c1444 c1462
theorem c1464 : K l1146 l1145 4097 := W (by decide +kernel) c1463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1465 : K l1143 l1195 4097 := page (size:=47) (bits:=0x284fa1bb0f3999a1bb0f382ac08e6408e660ab023990239a602399) (by decide +kernel)
theorem c1466 : K l1143 l1145 4097 := B (p:=8191) (by decide) c1464 c1465
theorem c1467 : K l1143 l1142 4097 := B (p:=7873) (by decide) c1400 c1466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1468 : K l1199 l1196 8193 := page (size:=434) (bits:=0x11ea02391fc0fe00f8efc0de640de663bf03701799017990370179901799817c03e3bf998efc05e6405e6403e3bf998efc05e69017a6903f803e0379980dc05e6405e602799817c03e9805e9a403ea6017a6991fc0fe00f8efc0de602799037a6027998efc0dc05e9a405e02799809e640dc05e9a405e02799809e6605f00f8efe9a63bf017a6800e6405e800e66800e6403e3bfa698efc05e800e66800e6405e800e66800e6903f803e037a60279980dc05e800e66800e6405e027800e6600399809e00399800e6605f00fa800e66017a003a69a003a6900fa800e69805e800e801e66801e66800ea04399a802e9a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1469 : K l1198 l1200 8193 := page (size:=368) (bits:=0x47889e8afc08e6408e66808e47f03f9903f9991fc0fe640fe66227a2bf02382dd1fe651fe660b747f9947f803e6600f9902391fe6647f9803e66808e47f803e3bf998efc05e9a405e9a600fa9805e9a647f803e3bfa0b30039900399a0b300399003998efc05e82cc00e6400e0739981ce6682cc00e9a400e0739981ce6405e82cc00e9a400e0739981ce6682cc00e825e66825e6400e073a6981ce9aa6f05700b9900b9905700b9900b99803ea0b3003a09799a0979900381ce9a0579981ce815c02e6402e66815c02e9a402e9a4) (by decide +kernel)
theorem c1470 : K l1198 l1196 8193 := B (p:=9343) (by decide) c1468 c1469
theorem c1471 : K l1198 l1196 4097 := W (by decide +kernel) c1470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1472 : K l1197 l1201 4097 := page (size:=18) (bits:=0x21a7889e9a6a02399) (by decide +kernel)
theorem c1473 : K l1197 l1196 4097 := B (p:=8191) (by decide) c1471 c1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1474 : K l1206 l1202 8193 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1475 : K l1208 l1207 16385 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1476 : K l1211 l1209 65537 := page (size:=401) (bits:=0xab02380fe00f849c0de838e5809e0e399838e640de838e66027838e660e399849c0dc05e838e66838e9a405e027838e9a60e3a69809e0e3a69838e9a40dc05e838e1339984ce66838e133987fe66133a61ff99017809e0e384ce61ff007990079984ce0079987fc01e6401e660e384ce0079987fc01e6401e66133801e661ff0079900799809e0e384ce987fe9a6133a987fe9a60e384cea61ffa9aa6133aa61ffaaa4817c03e127a0e3a69a0e384ce987fe9a6133a987fe9a6127017a0e3a0078a1e6628799a007a9a9000f849e838ea28799aa900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1477 : K l1214 l1212 65537 := page (size:=170) (bits:=0x22a728f03f803e037898c1de1df273003a6ffa1f70139901399a0139a69bfe00b87de8b3e66a1e39987de8b3e1e346b9946b9b1d57c29e6560a799878e0a799829e66a1e3829e66301b9a406e69998c06e9a406e69829e01ba6a601ba9a900000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1478 : K l1213 l1215 65537 := page (size:=342) (bits:=0x22a728f03f803e037898c1de666263077027989ce5027a690279a6037017898c1de1df273999a69898c1de1df273999a69017898c1dc09e2739989ce6409e9a409e9a626307702789ce66273a69027a9a9027a9a9817c03e898c1de27399a69805e26307789ce9a6a07b0079900799a801e6626307789ce9bfe66a6a07ba6a6aa403e898c1de273a69a81ee66a9805e26307789ce9bfc01ea6a401ea6a90003f8c9c03e037aa6027a9aa6037017aa007a6900803eaa4) (by decide +kernel)
theorem c1479 : K l1213 l1212 65537 := B (p:=131071) (by decide) c1477 c1478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1480 : K l1218 l1216 131073 := page (size:=55) (bits:=0x803ea0e30039900399805e838c00e9a400e9a6838c00e9a9003a9a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1481 : K l1220 l1219 131073 := page (size:=317) (bits:=0x3f8c9c03e037a00399809e00399800e66037017a003a69a003a69017809e003a69800e9a6027800e816e66a6003a05b99a900f80de800e9a6027800e9a6003a46f05b9905b99a46f9980dc05e800e91bc16c01e690079905b007a69007a69a46f007802e6600b99007802e6600b99a003a46f05ba013aa9a81ae830c06e6406e66830c06e6901b9a40017809e003a46f05b007a013aa9a81ae806e66806e690008c9c17c03ea003a6a40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1482 : K l1222 l1221 131073 := page (size:=143) (bits:=0xfe00f80de800e66027800e660039980dc05e800e66800e9a405e027800e9a6003a69809e003a69800e9a605f00fa800e9a6017a003a007a69a007802e6600b99003ea003a9a802e64) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1483 : K l1224 l1223 131073 := page (size:=405) (bits:=0x205f00f84ae26307789cc38c00e6560e30039900399838c00e65a0039984ac05e26307789cc38c00e6400e6400e660e30039a400e660e30039900399898c1de2730e3003a690039a400e69838c00e9a400e9a60e3003a69003a69017a00399a003a6900f84ae26307789cc38c00e6400e6400e660e30039900399838c00e6400e66800e6612b017898c1de2730e3003a69003a69003a69838c00e9a400e9a60e3003a69003a69898c1de2730e3003a69bfe9ce5400e9a9003a6a60e3003a07b05b9905b99a07b99003a07b99a07b9802e660e3003a05b99a9003a9a9017a003a69a003a9a9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1484 : K l1217 l1225 131073 := page (size:=306) (bits:=0x803e12b037898c1de666263077027990279902799037a60279984ac0dc05e2630779838c00e659898c1de1df2730e300399560e30039900399838c00e65017898c1dc09e2730e300399589cc38c00e6400e6400e6409e0e30039900399838c00e6400e6409e0e30039960e30039900399898c1dc09e2730e300399003990039989cc38c00e6400e6400e6409e0e30039900399838c00e6400e6409e0e30039900399838c00e6400e640dc05e9a00399017809e00399800e66027800e6600399) (by decide +kernel)
theorem c1485 : K l1217 l1223 131073 := B (p:=262111) (by decide) c1483 c1484
theorem c1486 : K l1217 l1221 131073 := B (p:=235519) (by decide) c1482 c1485
theorem c1487 : K l1217 l1219 131073 := B (p:=186859) (by decide) c1481 c1486
theorem c1488 : K l1217 l1216 131073 := B (p:=163819) (by decide) c1480 c1487
theorem c1489 : K l1217 l1216 65537 := W (by decide +kernel) c1488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1490 : K l1210 l1226 65537 := page (size:=340) (bits:=0x22a728f1f303f803e12b037990379984ac0dc05e6405e6263077027990279940dc05e6405e6605f00f84ae6612b017898c1de666263077999017a6900f84ae263077996612b017898c1de666263077999017a6903f803e0379980dc05e9a405e02799809e6605f00fa9805e9a403ea6017a9a903f8c9c03e0379980dc05e9a405e02799809e6403e037a60279980dc05e9a405e02799809e698c9c17c03ea6017a6a403ea6017a9a905f00fa9805ea6a403ea9805ea9aa600fa6017a69) (by decide +kernel)
theorem c1491 : K l1210 l1216 65537 := B (p:=131071) (by decide) c1489 c1490
theorem c1492 : K l1210 l1212 65537 := B (p:=94207) (by decide) c1479 c1491
theorem c1493 : K l1210 l1209 65537 := B (p:=81919) (by decide) c1476 c1492
theorem c1494 : K l1210 l1209 32769 := W (by decide +kernel) c1493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1495 : K l1231 l1227 131073 := page (size:=41) (bits:=0x817c03e127a003a1eba013a69a013a34399a3439900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1496 : K l1234 l1232 524289 := page (size:=343) (bits:=0xdc05e800e13387ac01e804e66804e6401e804e66804e661ff1eb007a01399a01399007a01399a013a691eb007a013a69a013a69007a013a69a013a9a984ce1eb007802e9a9802ea6a401e00ba9a9802ea6a61ff1eb007802ea9aa600baa1e399aa1e3a14c29e666301b99429e601b99829e01b99806e6401e00baa1e399aa1e3a14c29e66301b9901b99998c06e6406e6429e01b99806e660a7806e6601b9907ac01e00baa1e3a14e66301b9901b99806e66806e9a400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1497 : K l1233 l1235 524289 := page (size:=203) (bits:=0xdc05e800e87ac01e6401e6687ac01e6401e66800e87ae69a1eb802e6600b99017809e003a1eb0079a401e9a687ac01e00b99802e6401e00b99802e66003a1eb007a69007a6804e6687ac01e00ba69802e9a401e00ba69802e9a9809e003a1eba013a69a013a34399a343990) (by decide +kernel)
theorem c1498 : K l1233 l1232 524289 := B (p:=655351) (by decide) c1496 c1497
theorem c1499 : K l1233 l1232 262145 := W (by decide +kernel) c1498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1500 : K l1230 l1236 262145 := page (size:=167) (bits:=0x2127037a0039a6027800e9a6003a69037a00384ce6613399809e00384ce1eb9987fc7ae647ae6613387ae661ff1eb991eb9802e6600384ce1eb9a61ff1eba691eba6984ce1eb802e6600b9987fc7ae00b99802e647ae00b9a600ba69) (by decide +kernel)
theorem c1501 : K l1230 l1232 262145 := B (p:=524287) (by decide) c1499 c1500
theorem c1502 : K l1230 l1232 131073 := W (by decide +kernel) c1501
theorem c1503 : K l1230 l1227 131073 := B (p:=262111) (by decide) c1495 c1502
theorem c1504 : K l1230 l1227 65537 := W (by decide +kernel) c1503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1505 : K l1229 l1237 65537 := page (size:=166) (bits:=0x80fe00f849c0de9809e640de9809e66127037017a69017809e660279a40dc05e9a9017809e9a6027a69817c03e127a6a6127017a9a9017a9a84ce6403e127a9a9849c05ea6a9017a84ce66a13387ae661ff1eb991eb99) (by decide +kernel)
theorem c1506 : K l1229 l1227 65537 := B (p:=131071) (by decide) c1504 c1505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1507 : K l1228 l1238 65537 := page (size:=333) (bits:=0x8e03f803e1270379903799849c0dc05e6405e640dc05e6405e6605f00f849e6612701799017a6900f849e66127017a69017a6980fe00f849c0de9809e640de9809e66127037017a69017809e6602799037017a69017809e6602799817c03e127a69849c05e9a4df0e3003990039900399017a4df0e3003990039900399a4df0e300399003990039900f849e9a4df0e3003995849c05e937c38c00e6400e6400e66937c38c00e6400e6400e6405e937c38c00e6400e6400e66937c38c00e6133990039900399) (by decide +kernel)
theorem c1508 : K l1228 l1227 65537 := B (p:=94207) (by decide) c1506 c1507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1509 : K l1242 l1239 131073 := page (size:=18) (bits:=0x200fa9805e9a00399) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1510 : K l1244 l1243 131073 := page (size:=381) (bits:=0x3f8c9c03e037a60279980dc05e9a405e0279800e66027800e660039900f80de9809e66037017a00399a00399017809e00399800e66027800e660039a632705f00fa9805e800e66800e6403ea00399805e800e9a6800e9a417c03ea00399805e800e9a6800e91bc7ae647ae6691bc7ae647ae6403ea003a69805e800e91bc7ac01e9a01399007a01399a013991eb007a01399a01399007a01399a01399a46f1eb007802e9a600ba9a9007802ea6a600ba9a91eb007802ea6a600ba9aa401e00ba9aa600baa6aa4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1511 : K l1241 l1245 131073 := page (size:=129) (bits:=0x3f803e037981dc09e6409e6603701781de660779901781dc09e6409e660770279902799817c03e81de6601781de660779900fa07799805e07789cc00e65800e6607789cc00e6400e6600399) (by decide +kernel)
theorem c1512 : K l1241 l1243 131073 := B (p:=186859) (by decide) c1510 c1511
theorem c1513 : K l1241 l1239 131073 := B (p:=163819) (by decide) c1509 c1512
theorem c1514 : K l1241 l1239 65537 := W (by decide +kernel) c1513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1515 : K l1240 l1246 65537 := page (size:=164) (bits:=0x22a728f03f803e0379980dc05e6405e6605f00fa60179900fa6017981de640fe32700f80de66037017990179900f80de660370179a405e02799809e6632705f00fa6017a6900fa6017a6905f00fa6017a6900fa9805e9a600fa601799) (by decide +kernel)
theorem c1516 : K l1240 l1239 65537 := B (p:=131071) (by decide) c1514 c1515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1517 : K l1205 l1247 65537 := page (size:=378) (bits:=0x238a9ca3c7cc0fe00f99817c03e612b01799403e612b017990179903f803e6605f00f9805e6403e60179903f8c9c03e6403e603701799017998c9c17c03e60179900f9805e6417c03e9805e6403e9805e6600f9805e662a728f1f303f803e12b037990379984ac0dc05e6405e640dc05e6405e6605f00f84ae6612b017990179900f84ae6612b017990179903f803e0379980dc05e6405e6605f00fa60179900fa6017a6903f8c9c03e0379980dc05e6405e6403e0379980dc05e6405e6027998c9c17c03e9805e6900fa6017a6905f00fa6017a6900fa9805e9a600fa601799) (by decide +kernel)
theorem c1518 : K l1205 l1239 65537 := B (p:=94207) (by decide) c1516 c1517
theorem c1519 : K l1205 l1227 65537 := B (p:=81919) (by decide) c1508 c1518
theorem c1520 : K l1205 l1227 32769 := W (by decide +kernel) c1519
theorem c1521 : K l1205 l1209 32769 := B (p:=62983) (by decide) c1494 c1520
theorem c1522 : K l1205 l1209 16385 := W (by decide +kernel) c1521
theorem c1523 : K l1205 l1207 16385 := B (p:=20479) (by decide) c1475 c1522
theorem c1524 : K l1205 l1207 8193 := W (by decide +kernel) c1523
theorem c1525 : K l1205 l1202 8193 := B (p:=16381) (by decide) c1474 c1524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1526 : K l1250 l1248 16385 := page (size:=317) (bits:=0xb0e37b82ac08e0b7872c03e60179900f99803e9805e660b7872c03e9805e6403e9805e6600fa6017a6902382de00fa601799803e9805e9a60b7803ea15e66017a15e6685799803ea00399805e800e66800e9a60ab02382de1cb00fa6017a6900fa6017a69803ea6017a9a982de1cb00fa9805e800e66800e6403ea0af0039900399805e82bc00e69003a69a0af003a69003a69803ea003a05b99a9008e0b7803ea9805ea9aa40) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1527 : K l1249 l1251 16385 := page (size:=479) (bits:=0xb0e37b871c2ac08e0b71f3991f39982dc7ce647ce6408e0b79982de64b300f9900f990ab02382de660b7872c03e65803e6408e0b79803e660b7803e6600f99871c2ac08e0b71f3991f39982dc7ce4b31cb00f995803e647ce4b300f9900f99803e6408e0b7992cc03e6403e660b792cc03e6403e664b300f9900f990ab02382de1cb00f99600f9982de1cb00f9900f99803e6408e0b7803e6600f9982de00f9849c05e6405e6600f849e6612701799017998dee1c7023a4b300f99692cc03e6403e6408e803e66803e12799849c05e6405e661c7023a4b300f9805e6403e601799a4b300fa60179900fa601799023a00f849e66127017a69017a69a00f849e9a00399849c05e800e66800e6405e800e613399a00384ce6613399) (by decide +kernel)
theorem c1528 : K l1249 l1248 16385 := B (p:=20479) (by decide) c1526 c1527
theorem c1529 : K l1249 l1248 8193 := W (by decide +kernel) c1528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1530 : K l1204 l1252 8193 := page (size:=432) (bits:=0x21872c38dee1c70ab02399023990ab023982dc0fe640fe6408e60b703f9903f99871c2ac08e60b72a71f303f9952a71f303f996408e60b72a703f9992a703f9990ab023982dc0fe640fe6408e0b703f9903f9982dc0fe640fe6637b871c08e62a703f999023980fe661c70238a9c0fe658a9c0fe66408e03f9980fe64b0e37b82ac08e0b703f9903f9982dc0fe640fe6408e0b703f9903f9982dc0fe640fe660ab02382dc0fe640fe660b703f9903f9817c03e6403e6408e0b703f9903f9982dc0fe00f99817c03e6403e640fe00f99817c03e6403e6637b808e03f9980fe00f99817c03e6403e6602380fe00f99817c03e6403e6603f803e60370179901799817c03e60179900fa601799) (by decide +kernel)
theorem c1531 : K l1204 l1248 8193 := B (p:=16381) (by decide) c1529 c1530
theorem c1532 : K l1204 l1202 8193 := B (p:=9343) (by decide) c1525 c1531
theorem c1533 : K l1204 l1202 4097 := W (by decide +kernel) c1532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1534 : K l1203 l1253 4097 := page (size:=113) (bits:=0x869e1872c38dee6637b992c38dee6637b99861e37b871c2ac08e6408e642ac08e6408e661c70ab02399023990ab02399023998dee0ab0239a408e6982ac08e69023a69) (by decide +kernel)
theorem c1535 : K l1203 l1202 4097 := B (p:=8191) (by decide) c1533 c1534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1536 : K l1258 l1254 8193 := page (size:=277) (bits:=0x286ec3ce0ab02382fe00fa4cc90e838e9a6aa2e30579905799a0e3a815e69a815ea6a9a4cc90c05e838e857c01e24b057a93793ba4fd0fc4de1e399878e661e399878e66878e66a6a4de4ee93f43f137878e9433bb993bb99a50ea7701b99601b99878e3bb806e6601b99a01b99878e806e66806e661e38eee01b99806e66806e69a1e3a01b99a01ba69aa01b99057aa1e38eee669000000) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1537 : K l1257 l1259 8193 := page (size:=376) (bits:=0x286ec3ce0ab02382fc0fe640fe660bf03f803e6605f00f9900f9903f83dc03e6403e660f705f00f9900f9905f00f9900f9902382fc0fe00f99817c03e6403e640fe0f700f9900f9983dc17c03e6403e6417c03e6403e660bf03f803e6605f00f9900f9903f83dc03e6403e660f705f00f9900f9805e6417c03e60179900f9805e660ab02380fe00f99817c03e6403e6603f803e6605f00f9805e6403e60179902380fe00f99817c03e6403e60179980fe00f80de660370179901799817c03e9805e6403e9805e6602380fe00f99817c03e6403e6603f803e6605f00f9805e6403e601799) (by decide +kernel)
theorem c1538 : K l1257 l1254 8193 := B (p:=16381) (by decide) c1536 c1537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1539 : K l1262 l1260 16385 := page (size:=200) (bits:=0x86ec3ce0ab02382fe3e700f9960f700f9900f9982fe3e700f9900f9983dc03e60179900f9805e6408e0bf803e660f700f9900f9805e660bf803e9805e660f700fa60179900fa60179982ac08e803e601799a00fa601799023a00fa601799a00fa6017a69808e803e601799a00fa601799) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1540 : K l1264 l1263 16385 := page (size:=166) (bits:=0x995c3ce02382fe660bf99808e9a00f990f3975c08e0bf983dc03e6403e660bf803e660f700f9900f9902382fe00f9983dc03e6403e660bf803e660f700f9805e6403e601799975c08e803e66803e9805e6408e803e601799a00fa6017a69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1541 : K l1261 l1265 16385 := page (size:=335) (bits:=0x920ce1c6ec3ce1c70ab0238a3c7cc2fe642fe642fe6628f1f30bf990bf990bf990238a3c2fe642fe6628f0bf990bf990ab02382fe660bf9902382fe660bf983dc03e6403e661c70ab0238a3c7ce66628f1f39990238a3e6628f92cc03e6590ab023a6803e6408e9a00f99871c08e28f998a3e6408e9a00f991bb0f382ac08e0bf9982fe6408e0bf9982fe00f9983dc03e6403e660ab023a6803e6408e803e66803e66023a6803e666670ab023a69023a6a9ec03e6403e642ac08e9a00f99023a00f99a00f99) (by decide +kernel)
theorem c1542 : K l1261 l1263 16385 := B (p:=29209) (by decide) c1540 c1541
theorem c1543 : K l1261 l1260 16385 := B (p:=20479) (by decide) c1539 c1542
theorem c1544 : K l1261 l1260 8193 := W (by decide +kernel) c1543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1545 : K l1256 l1266 8193 := page (size:=358) (bits:=0x861d33e4833871bb0f3871c2ac08e6408e642ac08e6408e60bf03f9903f99871c2ac08e6408e62a728f03f99642ac08e603f99023980fe661c702399023980fe646ec3ce0ab02399023982fc0fe640fe660ab023980fe6408e603f99808e666670ab02399023980fe642ac08e603f99023980fe666570f3808e66023980fe643ce5d7023982fc0fe640fe6408e60bf03f9903f99975c08e603f9902380fe6603f9986ec3ce0ab02382fc0fe640fe660bf03f9903f9902382fc0fe640fe660bf03f9903f9982ac08e03f9980fe6408e03f9980fe6602380fe6603f99) (by decide +kernel)
theorem c1546 : K l1256 l1260 8193 := B (p:=16381) (by decide) c1544 c1545
theorem c1547 : K l1256 l1254 8193 := B (p:=10159) (by decide) c1538 c1546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1548 : K l1268 l1267 8193 := page (size:=167) (bits:=0x478b0e1bb0f382ac08e6408e660ab0239902399808e660f3808e66023998b0e1bb0f382ac08e60b70bf990bf9902382dc2fe642fe660b70bf990bf9982ac08e0b79982de6408e0b79982de6602382de660b79983ce02382fe660bf99808e9a00f99) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1549 : K l1271 l1269 16385 := page (size:=148) (bits:=0x61e4831bb0f3871c2ac08e6408e642ac08e6408e661c70ab023990239a42ac08e690239a61c70239902399999c2ac08e6408e642ac08e6408e6986ec3ce0ab02382fe660bf9902382fe660bf9982ac08e9a408e9a6023a69) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1550 : K l1270 l1272 16385 := page (size:=398) (bits:=0x61cb0d33e48338785b1bb0f38afc71c2ac08e6408e642ac08e6408e6471c2ac08e6408e642ac08e6408e662bf1c70ab02399023990ab02399023991c70ab02399023990ab02399023998afc71c08e6408e6471c08e6408e6646ec3ce0ab023990239982ac08e6408e66023998afd99c2ac08e6408e642ac08e6408e6599c2ac08e6408e642ac08e6408e666570f3808e66023990f3975c08e6408e665d70239902399920ce1c3ce1c70239902399871c08e6408e643ce02399808e6666702399023992c386ec3ce2bf0ab02399023990ab02399023998afc2ac08e60b799023982de642ac08e690239a62bf023990239983ce023982fe66023a69) (by decide +kernel)
theorem c1551 : K l1270 l1269 16385 := B (p:=18541) (by decide) c1549 c1550
theorem c1552 : K l1270 l1269 8193 := W (by decide +kernel) c1551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1553 : K l1255 l1273 8193 := page (size:=198) (bits:=0x889c61cb0d33e48338785b1bb0f399991bb0f39999995c3ce643ce664833870f3990f39992c386ec3ce2bf0ab02399023990ab02399023998afc2ac08e6408e642ac08e6408e662bf0239960f3808e6602399187920c6ec3ce61c70ab02399023990ab02399023999986ec3ce0ab023990239982ac08e6408e6602399) (by decide +kernel)
theorem c1554 : K l1255 l1269 8193 := B (p:=16381) (by decide) c1552 c1553
theorem c1555 : K l1255 l1267 8193 := B (p:=10159) (by decide) c1548 c1554
theorem c1556 : K l1255 l1254 8193 := B (p:=9343) (by decide) c1547 c1555
theorem c1557 : K l1255 l1254 4097 := W (by decide +kernel) c1556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1558 : K l330 l1274 4097 := page (size:=160) (bits:=0x21a73d3889c61cb0d33e48338785b1bb0f39951bb0f3996664833870f39952c386ec3ce6660f399187920c6ec3ce6561bb0f39998b0e1bb0f399983ce64f4e1874cf920ce1c6ec3ce6646ec3ce66666570f3990f39986ec3ce66686ec3ce60ab02399023999) (by decide +kernel)
theorem c1559 : K l330 l1254 4097 := B (p:=8191) (by decide) c1557 c1558
theorem c1560 : K l330 l1202 4097 := B (p:=7873) (by decide) c1535 c1559
theorem c1561 : K l330 l1196 4097 := B (p:=7129) (by decide) c1473 c1560
theorem c1562 : K l330 l1142 4097 := B (p:=5839) (by decide) c1467 c1561
theorem c1563 : K l330 l896 4097 := B (p:=5119) (by decide) c1399 c1562
theorem c1564 : K l330 l896 2049 := W (by decide +kernel) c1563
theorem c1565 : K l330 l350 2049 := B (p:=3967) (by decide) c1091 c1564
theorem c1566 : K l330 l348 2049 := B (p:=2851) (by decide) c431 c1565
theorem c1567 : K l330 l346 2049 := B (p:=2539) (by decide) c430 c1566
theorem c1568 : K l330 l346 1025 := W (by decide +kernel) c1567
theorem c1569 : K l330 l344 1025 := B (p:=1471) (by decide) c429 c1568
theorem c1570 : K l330 l342 1025 := B (p:=1459) (by decide) c428 c1569
theorem c1571 : K l330 l340 1025 := B (p:=1279) (by decide) c427 c1570
theorem c1572 : K l330 l340 513 := W (by decide +kernel) c1571
theorem c1573 : K l330 l338 513 := B (p:=991) (by decide) c426 c1572
theorem c1574 : K l330 l336 513 := B (p:=919) (by decide) c425 c1573
theorem c1575 : K l330 l334 513 := B (p:=619) (by decide) c424 c1574
theorem c1576 : K l330 l334 257 := W (by decide +kernel) c1575
theorem c1577 : K l330 l332 257 := B (p:=367) (by decide) c423 c1576
theorem c1578 : K l330 l332 129 := W (by decide +kernel) c1577
theorem c1579 : K l330 l328 129 := B (p:=229) (by decide) c422 c1578
theorem c1580 : K l330 l328 65 := W (by decide +kernel) c1579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1581 : K l329 l1275 65 := page (size:=433) (bits:=0x22ff8fde49346719f86ad08cd7e64d7e64d7e661ab42335f9935f9935f9881e6467e9a658735f9935f99924cd6c67e1ab42386fe664eb1bf991bf99881c6fe646fe661ab423a64eb99881e6467e1ab42386fe664eb1bf991bf99881c6fe646fe629327f04b9904b9927f04b9904b9986ad08e993ae627b04b9904b99881e27b04b9904b998a4c9ec12e6412e649ec12e61a7047990479904b9869c11e6411e64d6e587a67fb99961e99fee04b99812e61a70479904799915e19f986e1bf9986fe6661ba689ec12e6412e6619fa1bf812e6627f04b9869c11e6411e6412e61a70479904799a89ec12e1a79a61a7047a69047a6904b869e9a61a7047a69047a9a9) (by decide +kernel)
theorem c1582 : K l329 l328 65 := B (p:=127) (by decide) c1580 c1581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1583 : K l196 l1276 65 := page (size:=182) (bits:=0x40e2ff8fde4933cb46719f995649335b3cb19f9919f993cb19f9919f9935b99915e19f99867e662ff8fde4933cb46719f986acd7e64d7e6467e6467e635f999924cd6cf2c67e1ab9986ae6467e9a4f2c67e1ab9986ae6467e9a4d6e58799961e66457867e61b99986e6619fa69) (by decide +kernel)
theorem c1584 : K l196 l328 65 := B (p:=73) (by decide) c1582 c1583
theorem c1585 : K l196 l328 33 := W (by decide +kernel) c1584
theorem c1586 : K l196 l192 33 := B (p:=61) (by decide) c421 c1585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1587 : K l195 l1277 33 := page (size:=319) (bits:=0x353840e2772ff992ff8fde664579989dcbfe3f74439944399915e64bfe3f799915e6610389dcbfe3f74430eb990eb994430eb990eb99915c3ae643ae64bfe3f70eb990eb8d6e6635b99915c3ae690eba6989dcbfe3f74430eb904d19e6519e6641346799467990eb93ce664f3994430eb904cd6e64d6e6641335b9935b990eb8d6d3ce653ce6635b4f3994f399915c3ae41399904e643ae41399904e64bfe3f70eb919e66467990eb8d6e6635b86ae661ab99915c3ae9a61b990eba21399a9) (by decide +kernel)
theorem c1588 : K l195 l192 33 := B (p:=37) (by decide) c1586 c1587
theorem c1589 : K l195 l192 17 := W (by decide +kernel) c1588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1590 : K l194 l1278 17 := page (size:=58) (bits:=0x2537840e62772ff992ff998ecc40e2ff998bfe3f79991038bfe662ff8fde6645799) (by decide +kernel)
theorem c1591 : K l194 l192 17 := B (p:=31) (by decide) c1589 c1590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1592 : K l1285 l1279 65 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1593 : K l1287 l1286 257 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1594 : K l1289 l1288 257 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1595 : K l1292 l1290 4097 := page (size:=1) (bits:=0x0) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1596 : K l1294 l1293 8193 := page (size:=34) (bits:=0x85ea023882e00fa84ee94ba69a52e9a900) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1597 : K l1296 l1295 8193 := page (size:=285) (bits:=0x85ea023882e00fa601794be6652f99803e94be6601794be6994be9a620b803e94be13b003990039984ec00e6400e6601794be13b00394ce665339900394ce665339984ec00e9a00799003a00799a0079994be13b00394ce99f1e66533a67c79900394ce99f1e6994cea53c02e659f1e00b99802e6613b003aa6a00b99003aa6a00ba69803e94be00394cea53e013913e6644f99804e44f99913e6400) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1598 : K l1291 l1297 8193 := page (size:=256) (bits:=0x217a953808e66957023990239882e66a54e02382de660b798bec03e6403e66957023a95b2fb00f9900f992fb00f9900f9805e66a56cbec03e9805e6403e9805e64bec03e9805e6900fa6017a69023a2fb00f979e665e7017a69017a6900f979e69979c05e9a405ea6a68bec03e5e7a00399a003a9a9979c05e800e801e66801e00b99802e64003e5e7a003a9a90) (by decide +kernel)
theorem c1599 : K l1291 l1295 8193 := B (p:=9343) (by decide) c1597 c1598
theorem c1600 : K l1291 l1293 8193 := B (p:=8467) (by decide) c1596 c1599
theorem c1601 : K l1291 l1293 4097 := W (by decide +kernel) c1600
theorem c1602 : K l1291 l1290 4097 := B (p:=8191) (by decide) c1595 c1601
theorem c1603 : K l1291 l1290 2049 := W (by decide +kernel) c1602
theorem c1604 : K l1291 l1290 1025 := W (by decide +kernel) c1603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1605 : K l1284 l1298 1025 := page (size:=61) (bits:=0xa04ba17c69e6233999a17c69c11e2339988ce6411e2339988ce9a411e2339988ce69) (by decide +kernel)
theorem c1606 : K l1284 l1290 1025 := B (p:=1951) (by decide) c1604 c1605
theorem c1607 : K l1284 l1290 513 := W (by decide +kernel) c1606
theorem c1608 : K l1284 l1290 257 := W (by decide +kernel) c1607
theorem c1609 : K l1284 l1288 257 := B (p:=487) (by decide) c1594 c1608
theorem c1610 : K l1284 l1286 257 := B (p:=463) (by decide) c1593 c1609
theorem c1611 : K l1284 l1286 129 := W (by decide +kernel) c1610
theorem c1612 : K l1284 l1286 65 := W (by decide +kernel) c1611
theorem c1613 : K l1284 l1279 65 := B (p:=127) (by decide) c1592 c1612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1614 : K l1283 l1299 65 := page (size:=53) (bits:=0x40e92dc3ae9a43ae9a692dc3ae884e66a90eba213a69aa04b99) (by decide +kernel)
theorem c1615 : K l1283 l1279 65 := B (p:=73) (by decide) c1613 c1614
theorem c1616 : K l1283 l1279 33 := W (by decide +kernel) c1615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1617 : K l1282 l1300 33 := page (size:=60) (bits:=0x23b3103a4b799a4b7867e6619f99103a4b7867e6619f99a4b7867e9a619fa69) (by decide +kernel)
theorem c1618 : K l1282 l1279 33 := B (p:=61) (by decide) c1616 c1617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1619 : K l1281 l1301 33 := page (size:=64) (bits:=0xd4e10389de66277992de6610389de64b70eb990eb9989de4b70eb990eb9992dc3ae643ae69) (by decide +kernel)
theorem c1620 : K l1281 l1279 33 := B (p:=37) (by decide) c1618 c1619
theorem c1621 : K l1281 l1279 17 := W (by decide +kernel) c1620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1622 : K l1280 l1302 17 := page (size:=24) (bits:=0x2537840e663b3103a69103a69) (by decide +kernel)
theorem c1623 : K l1280 l1279 17 := B (p:=31) (by decide) c1621 c1622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1624 : K l1312 l1303 1025 := page (size:=350) (bits:=0x881e3c304b869c44e6444e661a71130479904799113047990479904b869c44e6444e661a71130479904799113047990479a62933c304b869c44e6444e661a7113047889e5889e6411e22799889e6444c11e9a411e9a412e1a71139889e5113a69869c44c11e22799889e6411e22799889e6444c11e9a411e9a4f0c12e1a71139889e5113a69869c44c11e22799889e6411e22799889e6444c11e9a411e9a412e1a7113889e6622799113a69869c44c11e22799889e6411e22799889e44799911e6444c11e9a44799047a44799a44799) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1625 : K l1311 l1313 1025 := page (size:=252) (bits:=0x108e3cf8c2ddbcf0c12e6412e64f0c12e6412e64f0c12e61a71130479904799113047990479904b9869c44c11e6411e6444c11e6411e667373c304b9904b9869c44c11e6411e6444c11e6411e64f0c12e61a71130479904799113047990479904b9869c44c11e6411e6444c11e6411e664eb8f0c12e6113047990479904b844e6611304799047998f0c12e11399844c11e6411e6412e11399844c11e6411e69) (by decide +kernel)
theorem c1626 : K l1311 l1303 1025 := B (p:=1279) (by decide) c1624 c1625
theorem c1627 : K l1311 l1303 513 := W (by decide +kernel) c1626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1628 : K l1310 l1314 513 := page (size:=47) (bits:=0x21ab4238638f3e66993ae04b99812e66207812e6629304b9904b99) (by decide +kernel)
theorem c1629 : K l1310 l1303 513 := B (p:=751) (by decide) c1627 c1628
theorem c1630 : K l1310 l1303 257 := W (by decide +kernel) c1629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1631 : K l1309 l1315 257 := page (size:=158) (bits:=0x24ef86ad08e18c84e3cf998f3e6484e9a484e4eb9993ae6484e20799881e661ab4232138f3e663cf9921393ae664eb98f0c12e6412e6484e20798a4cf0c12e6412e64f0c12e6412e662078f0c12e6412e662933c304b9904b993c304b9904b99) (by decide +kernel)
theorem c1632 : K l1309 l1303 257 := B (p:=487) (by decide) c1630 c1631
theorem c1633 : K l1309 l1303 129 := W (by decide +kernel) c1632
theorem c1634 : K l1309 l1303 65 := W (by decide +kernel) c1633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1635 : K l1308 l1316 65 := page (size:=30) (bits:=0xa0eb93be664ef86ad08e18e5661ab423999) (by decide +kernel)
theorem c1636 : K l1308 l1303 65 := B (p:=127) (by decide) c1634 c1635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1637 : K l1307 l1317 65 := page (size:=35) (bits:=0x103a0eb99a0eb8f2d3be653be663cb4ef994ef99) (by decide +kernel)
theorem c1638 : K l1307 l1303 65 := B (p:=73) (by decide) c1636 c1637
theorem c1639 : K l1307 l1303 33 := W (by decide +kernel) c1638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1640 : K l1306 l1318 33 := page (size:=36) (bits:=0x8ecc40ea6a440ea6a4934ef19f9919f994ef99) (by decide +kernel)
theorem c1641 : K l1306 l1303 33 := B (p:=61) (by decide) c1639 c1640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1642 : K l1305 l1319 33 := page (size:=251) (bits:=0x19bcd4e3b31038dfce0e66637f38399a440e37f38399a637f3839f2df3e6669a63b31038dfce0e660eb998dfce0e7cba7f7cf0eb990eb990eb990eb9983ae660eb991038dfce0e7cb7cf0eb990eb990eb9983ae660eb998dfce0e7cb7cf0eba57e5a57e643ae690eba6983ae9a60eba693538ecc40e9a9103a9a98ecc40e83ae6683ae69103a0eba69a0eba21399a9) (by decide +kernel)
theorem c1643 : K l1305 l1303 33 := B (p:=47) (by decide) c1641 c1642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1644 : K l1304 l1320 33 := page (size:=179) (bits:=0x19ad9bcd4e86710389dcdfdf4ce0e564dfce0e5989dcdfdf4ce0e6664dfce0e66440e69a19c40e27737f7d3383999937f38399989dcdfdf4ce0e6664dfce0e66440e9a4d4e10389de6627799840e2779989de60eb99353840e2779989de6610389de66277910c3ae643ae660eb99) (by decide +kernel)
theorem c1645 : K l1304 l1303 33 := B (p:=37) (by decide) c1643 c1644
theorem c1646 : K l1304 l1303 17 := W (by decide +kernel) c1645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1647 : K l193 l1321 17 := page (size:=85) (bits:=0x94dd9ad9be8671039910399840e661039966b66f8ecc40e637f38396440e637f3839998ecc40e691039a63b3103a69103a69) (by decide +kernel)
theorem c1648 : K l193 l1303 17 := B (p:=31) (by decide) c1646 c1647
theorem c1649 : K l193 l1279 17 := B (p:=29) (by decide) c1623 c1648
theorem c1650 : K l193 l192 17 := B (p:=23) (by decide) c1591 c1649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1651 : K l2 l1322 17 := page (size:=122) (bits:=0x226e51d2ee66b66f99840e6666b66f353840e6610399353840e6610399353840e6610398f5e652ee98d4e10399840e694bba103998d4e10398f5cbfe6661038f5cbfe563d72ff999) (by decide +kernel)
theorem c1652 : K l2 l192 17 := B (p:=19) (by decide) c1650 c1651
theorem c1653 : K l2 l192 9 := W (by decide +kernel) c1652
theorem c1654 : K l2 l1 9 := B (p:=11) (by decide) c248 c1653
theorem c1655 : K l2 l1 5 := W (by decide +kernel) c1654
theorem c1656 : K l2 l1 3 := W (by decide +kernel) c1655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem c1657 : K l0 l1323 3 := page (size:=14) (bits:=0x2a7d74bb994bb99) (by decide +kernel)
theorem c1658 : K l0 l1 3 := B (p:=3) (by decide) c1656 c1657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excludes_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm : 128 ≤ padicValNat 2 n) (h4 : padicValNat 2 n % 4 = 2) : ¬3 ∣ padicValNat 2 n := by
  intro h3
  obtain ⟨hp,h5,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hs
  rw [he] at E
  have C := UnitaryFourth.context hp h5 E hm h4 h3
  apply c1658 C
  refine ⟨?_,by decide,?_,?_⟩
  · obtain ⟨a,b,c,d,e⟩ := UnitaryFourth.initial C h4 h3
    intro p hp
    change p ∈ ([7,13,79,157,313] : List ℕ) at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro p hp
    change p ∈ ([5] : List ℕ) at hp
    exact (List.mem_singleton.mp hp) ▸ h5
  · intro p hp hl
    have := (C.hP p hp).1.two_le
    have := (C.hP p hp).2
    omega
end UnitaryFourth.Quick

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hs he h4 hm _ _ _ _ _ hd
  rcases hd with h3 | h5
  · exact (UnitaryFourth.Quick.excludes_three h hs he hm h4 h3).elim
  · exact (UnitaryFourth.Five.exclusion h hs he h4 (by omega) h5).elim
