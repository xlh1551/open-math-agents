import CloverFloor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ} {a : Bool}

noncomputable def clvU (n : ℕ) (S : Finset ℕ) := (ordinary n S).erase 3

theorem clv_full (n : ℕ) (S : Finset ℕ) : chrClosed n S (clvU n S) :=
  ⟨Subset.rfl, fun _ _ _ pm _ => pm⟩

theorem clv_split (D : Data n S) :
    arnRatio (clvU n S) = arnRatio (anchorForest n S) * arnRatio (crdOutside n S \ S) := by
  have dis : Disjoint (anchorForest n S) (crdOutside n S \ S) := by
    apply disjoint_left.mpr
    intro q qm h
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_insert_of_mem (mem_of_mem_erase qm))
  have eq : clvU n S = anchorForest n S ∪ (crdOutside n S \ S) := by
    ext q
    constructor
    · intro h
      obtain ⟨ne, mem⟩ := mem_erase.mp h
      obtain ⟨pn, nt, out⟩ := mem_filter.mp mem
      by_cases qm : q ∈ sourceForest n S 2
      · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨ne, qm⟩))
      exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨pn, fun hit => qm ((mem_insert.mp hit).resolve_left nt)⟩, out⟩))
    intro h
    rcases mem_union.mp h with left|right
    · exact ced_anchor n S left
    obtain ⟨qm, out⟩ := mem_sdiff.mp right
    have res := (crl_plain D qm out).2.2
    exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨(mem_sdiff.mp qm).1, by omega, out⟩⟩
  unfold arnRatio
  rw [eq, prod_union dis]

/-- The high case needs only a lower bound of four on the exponent,
allowing an exponent such as six. -/
theorem clv_repeated (D : Data n S) (lo : cinJ a ≤ n.factorization 11) :
    (∏ s ∈ S, cinGain (crdPower n s)) ≤
      (1+(1:ℚ)/11^cinJ a) * (1+1/17^4)^4 := by
  have shape : 11 ∈ S ∧ (S.erase 11).card = 4 := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  have first : cinGain (crdPower n 11) ≤ 1+(1:ℚ)/11^cinJ a := by
    have bound : 11^cinJ a ≤ crdPower n 11 := Nat.pow_le_pow_right (by decide) lo
    simpa only [Nat.cast_ofNat] using cin_upper_gain (p := 11) (by decide) bound
  have rest : (∏ s ∈ S.erase 11, cinGain (crdPower n s)) ≤ (1+(1:ℚ)/17^4)^4 := by
    calc
      _ ≤ ∏ _s ∈ S.erase 11, (1+(1:ℚ)/17^4) := by
        apply prod_le_prod (fun _ _ => by unfold cinGain; positivity)
        intro s sm
        simpa only [Nat.cast_ofNat] using cin_upper_gain (p := 17) (by decide) (cin_four D sm)
      _ = _ := by rw [prod_const, shape.2]
  rw [←mul_prod_erase S (fun s => cinGain (crdPower n s)) shape.1]
  exact mul_le_mul first rest (prod_nonneg fun _ _ => by unfold cinGain; positivity)
    (by positivity)

theorem clv_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) : arnRatio (clvU n S) ≤ cinU a := by
  have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have pm := (mem_sdiff.mp (crd_cover D sm)).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have even := cst_even D sm
  have lo : cinJ a ≤ n.factorization 11 := by
    unfold cinJ
    split_ifs with on
    · exact (ha.mp on).ge
    have ne := mt ha.mpr on
    omega
  have le : (2:ℚ)^17 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) large
  have first : 1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^17 := by
    linarith only [one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^17) le]
  rw [clv_split D, cin_identity D, cinU]
  exact mul_le_mul (mul_le_mul_of_nonneg_left first (by norm_num)) (clv_repeated D lo)
    (prod_nonneg fun _ _ => by unfold cinGain; positivity) (by positivity)

/-- These five vertices are forced before separating the two cases at 11. -/
theorem clv_first (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hit : q ∈ ([7,31,37,43,67] : List ℕ)) : q ∈ arn_terminals (clvU n S) := by
  have test : ∀ p ∈ ([7,31,37,43,67] : List ℕ), chrY false p * cinU true < (6619:ℚ)/10000 :=
    by decide +kernel
  have members : ∀ p ∈ ([7,31,37,43,67] : List ℕ), p ∈ clvList S := by
    unfold clvList citSelect
    split <;> decide +kernel
  have mem : q ∈ clvZ S := List.mem_toFinset.mpr (members q hit)
  let a := decide (n.factorization 11 = 2)
  have upper : arnRatio (clvU n S) ≤ cinU true :=
    (clv_upper (a := a) D large decide_eq_true_iff).trans
      (by cases a <;> decide +kernel)
  by_contra miss
  have sub : ({q} : Finset ℕ) ⊆ clvZ S := singleton_subset_iff.mpr mem
  have bound := clv_ratio D (clv_full n S) sub (by simpa using miss)
  rw [prod_singleton] at bound
  exact (test q hit).not_ge (bound.trans (mul_le_mul_of_nonneg_left upper
    (chr_y_pos false (clv_z_gt S mem)).le))

#print axioms clv_full
#print axioms clv_split
#print axioms clv_repeated
#print axioms clv_upper
#print axioms clv_first

end FiveSeedForest
