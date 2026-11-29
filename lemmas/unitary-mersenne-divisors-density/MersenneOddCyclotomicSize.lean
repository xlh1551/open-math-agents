import FermatPrimePowerIndices
import OddFiveMobiusDamping

open Polynomial
namespace MersenneOddPeriods
open scoped ArithmeticFunction.Moebius

/-- Positive integer value of the ordinary cyclotomic polynomial at two. -/
noncomputable def value (d : ℕ) : ℕ := ((cyclotomic d ℤ).eval 2).natAbs

theorem real_value (d : ℕ) : (value d : ℝ) = (cyclotomic d ℝ).eval 2 := by
  have e := eval_intCast_map (Int.castRingHom ℝ) (cyclotomic d ℤ) (2:ℤ)
  rw [←Int.cast_natCast (R:=ℝ),value,Int.natAbs_of_nonneg (cyclotomic_pos' d (by decide : (1:ℤ)<2)).le]
  simpa [map_cyclotomic_int] using e.symm

private theorem deficit (s : Finset ℕ) (f : ℕ → ℝ)
    (hn : ∀ j, 0≤f j) (h1 : ∀ j, f j≤1) :
    1-∑ j∈s,f j ≤ ∏ j∈s,(1-f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    rw [Finset.prod_insert ni,Finset.sum_insert ni]
    have mul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 i))
    nlinarith only [mul,mul_nonneg (hn i) (Finset.sum_nonneg (s:=s) fun j _ => hn j)]

private theorem odd_product (s : Finset ℕ) (odd : ∀ j∈s, Odd j) :
    (3:ℝ)/8 ≤ ∏ j∈s,(1-(1/2:ℝ)^j) := by
  let x := (1/2:ℝ)
  let T := s.filter (fun j => 3≤j)
  let M := max 3 (s.sup id+1)
  have x0 : 0≤x := by norm_num [x]
  have x1 : x≤1 := by norm_num [x]
  have sub : T⊆Finset.Ico 3 M := by
    intro j hj
    obtain ⟨mem,lo⟩ := Finset.mem_filter.mp hj
    have le := Finset.le_sup (f:=id) mem
    exact Finset.mem_Ico.mpr ⟨lo,by dsimp [M]; change j≤s.sup id at le; omega⟩
  have geom := geom_sum_Ico_mul_neg x (show 3≤M from le_max_left ..)
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j=>x^j) sub (fun j _ _ => pow_nonneg x0 j)
  have sm : ∑ j∈T,x^j ≤ 1/4 := by
    dsimp only [x] at geom bound ⊢
    nlinarith only [geom,bound,pow_nonneg (by norm_num : 0≤(1/2:ℝ)) M]
  have prod := deficit T (fun j => x^j) (pow_nonneg x0) (fun j => pow_le_one₀ x0 x1)
  have subset : s ⊆ insert 1 T := by
    intro j hj
    have o := Nat.odd_iff.mp (odd j hj)
    by_cases eq : j=1
    · simp [eq]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj,by omega⟩)
  have factors := Finset.prod_le_prod_of_subset_of_le_one (f:=fun j => 1-x^j) subset
    (fun j _ => sub_nonneg.mpr (pow_le_one₀ x0 x1)) (fun j _ _ => sub_le_self _ (pow_nonneg x0 j))
  have no : 1∉T := fun h => by have := (Finset.mem_filter.mp h).2; omega
  rw [Finset.prod_insert no,pow_one] at factors
  change (3:ℝ)/8 ≤ ∏ j∈s,(1-x^j)
  apply le_trans _ factors
  dsimp only [x] at prod sm ⊢
  linarith only [prod,sm]

/-- Elementary uniform size estimate on every odd-index cyclotomic value. -/
theorem size_bound {d : ℕ} (odd : Odd d) : 3*2^d.totient ≤ 8*value d := by
  let f := fun j : ℕ => (value j:ℝ)/(2:ℝ)^j.totient
  let g := fun j : ℕ => 1-(1/2:ℝ)^j
  have fp (j : ℕ) (_ : 0<j) : f j ≠ 0 := by
    dsimp [f]
    rw [real_value]
    exact ne_of_gt (div_pos (cyclotomic_pos' _ (by norm_num : (1:ℝ)<2)) (by positivity))
  have gp (j : ℕ) (hj : 0<j) : 0<g j :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hj.ne')
  have split (j : ℕ) (hj : 0<j) : ∏ k∈j.divisors,f k = g j := by
    have eq := congrArg (fun t : ℝ[X] => t.eval 2) (prod_cyclotomic_eq_X_pow_sub_one hj ℝ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at eq
    dsimp only [f,g]
    simp_rw [real_value]
    rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Nat.sum_totient,eq,div_pow,one_pow]
    field_simp
  have pos : 0<d := by have := Nat.odd_iff.mp odd; omega
  have inv := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero fp
    (fun j h => (gp j h).ne')).mp split d pos
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b ^ μ a)] at inv
  have low : (3:ℝ)/8 ≤ f d := by
    rw [←inv]
    apply (odd_product d.divisors (fun j hj => odd.of_dvd_nat (Nat.dvd_of_mem_divisors hj))).trans
    apply Finset.prod_le_prod
    · intro j _; exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · intro j hj
      have non := gp j (Nat.pos_of_mem_divisors hj)
      have le : g j ≤ 1 := sub_le_self _ (by positivity)
      rcases ArithmeticFunction.moebius_eq_or (d/j) with e|e|e <;> rw [e]
      · simpa only [zpow_zero] using le
      · simp [g]
      · rw [zpow_neg_one,←one_div,le_div_iff₀ non]
        exact (mul_le_mul_of_nonneg_right le non.le).trans (by simpa using le)
  have out := (le_div_iff₀ (by positivity : 0<(2:ℝ)^d.totient)).mp low
  exact_mod_cast (show (3:ℝ)*2^d.totient ≤ 8*(value d:ℝ) by linarith only [out])

#print axioms size_bound
end MersenneOddPeriods
