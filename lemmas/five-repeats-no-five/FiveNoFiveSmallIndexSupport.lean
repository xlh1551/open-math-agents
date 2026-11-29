import FiveNoFiveIndexShapes
namespace FiveNoFive

theorem indexSeven1777 : BadIndex (7*1777) :=
  badIndex_divisor (v:=5032620377) (by decide)
    (power_div (fuel:=14) (by decide) (by decide) (by decide +kernel))

private theorem square1777Prime : Nat.Prime 2638074169387 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=42)
    (fs:=[(2,1),(3,7),(191,1),(1777,2)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> norm_num1

theorem index1777_square : BadIndex (1777^2) := by
  apply badIndex (q:=2638074169387) square1777Prime (by decide)
    (power_div (fuel:=22) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u:=2095619) square1777Prime (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide

theorem exclusive_small_indices {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    ¬ (7∣padicValNat 2 n ∧ 1777∣padicValNat 2 n) := by
  rintro ⟨s,t⟩
  exact indexSeven1777 D ((by decide : Nat.Coprime 7 1777).mul_dvd_of_dvd_of_dvd s t)

/-- Even with no assumption on its size, an exponent supported on primes below
    1987 can only be 1, 7 or 1777. -/
theorem small_index_support {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (bound : ∀p, p.Prime → p∣padicValNat 2 n → p<1987) :
    padicValNat 2 n=1 ∨ padicValNat 2 n=7 ∨ padicValNat 2 n=1777 := by
  let a := padicValNat 2 n
  change ∀p, p.Prime → p∣a → p<1987 at bound
  change a=1 ∨ a=7 ∨ a=1777
  by_cases trivial : a=1
  · exact Or.inl trivial
  let d := a.minFac
  have pr : d.Prime := Nat.minFac_prime trivial
  obtain ⟨k,eq⟩ := Nat.minFac_dvd a
  change a=d*k at eq
  have ad : d∣a := eq ▸ dvd_mul_right _ _
  have ds := middle_prime_index D pr ad (bound d pr ad)
  by_cases one : k=1
  · exact Or.inr (by simpa only [eq,one,mul_one] using ds)
  let q := k.minFac
  have qp : q.Prime := Nat.minFac_prime one
  have qk : q∣k := Nat.minFac_dvd k
  have qa := qk.trans (show k∣a from eq ▸ dvd_mul_left _ _)
  have qs := middle_prime_index D qp qa (bound q qp qa)
  have pair : d*q∣a := eq ▸ Nat.mul_dvd_mul_left d qk
  rcases ds with d7|d17 <;> rcases qs with q7|q17
  · exact (additionalIndex49 D (by simpa only [d7,q7] using pair)).elim
  · exact (indexSeven1777 D (by simpa only [d7,q17] using pair)).elim
  · exact (indexSeven1777 D (by simpa only [d17,q7] using pair)).elim
  · exact (index1777_square D (by simpa only [d17,q17,pow_two,a] using pair)).elim

theorem gap_for_seven {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 7∣padicValNat 2 n) :
    padicValNat 2 n=7 ∨ 13951≤padicValNat 2 n := by
  obtain ⟨k,eq⟩ := hit
  by_cases unit : k=1
  · exact Or.inl (by simpa only [unit,mul_one] using eq)
  have res := D.residue
  have pos : 0<k := by omega
  let p := k.minFac
  have pp : p.Prime := Nat.minFac_prime unit
  have pk : p∣k := Nat.minFac_dvd k
  have d := pk.trans (show k∣padicValNat 2 n from eq ▸ dvd_mul_left _ _)
  have pair : 7*p∣padicValNat 2 n := eq ▸ Nat.mul_dvd_mul_left 7 pk
  have lo : 1987<p := by
    by_cases h : p<1987
    · rcases middle_prime_index D pp d h with s|s
      · exact (additionalIndex49 D (by simpa only [s] using pair)).elim
      · exact (indexSeven1777 D (by simpa only [s] using pair)).elim
    · by_contra! h'
      have s : p=1987 := by omega
      exact exclusive_binary_indices D ⟨eq ▸ dvd_mul_right _ _,s ▸ d⟩
  have res6 := index_one_mod_six D pp d
  have pklo := (show 1993≤p by omega).trans (Nat.minFac_le pos)
  exact Or.inr (eq ▸ Nat.mul_le_mul_left 7 pklo)

end FiveNoFive
#print axioms FiveNoFive.small_index_support
#print axioms FiveNoFive.gap_for_seven
