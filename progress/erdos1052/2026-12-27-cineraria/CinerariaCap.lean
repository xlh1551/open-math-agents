import CinerariaIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s x p j : ℕ} {S : Finset ℕ} {a : Bool}

def cinJ (a : Bool) : ℕ := if a then 2 else 4

def cinU (a : Bool) : ℚ :=
  (2/3:ℚ) * (1+1/2^17) * ((1+1/11^cinJ a) * (1+1/17^4)^4)

theorem cin_upper_gain (pos : 0 < p) (lo : p^j ≤ x) :
    cinGain x ≤ 1 + (1:ℚ)/(p:ℚ)^j := by
  have nz : 0 < x := (pow_pos pos j).trans_le lo
  rw [cin_gain nz]
  have le : (p:ℚ)^j ≤ x := by exact_mod_cast lo
  linarith only [one_div_le_one_div_of_le (by positivity : (0:ℚ) < (p:ℚ)^j) le]

theorem cin_height (D : Data n S) (sm : s ∈ S) (dv : j ∣ n.factorization s) :
    s^j ≤ crdPower n s := by
  have pm := (mem_sdiff.mp (crd_cover D sm)).1
  have pr := Nat.prime_of_mem_primeFactors pm
  have pos := pr.factorization_pos_of_dvd D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  exact Nat.pow_le_pow_right pr.pos (Nat.le_of_dvd pos dv)

theorem cin_four (D : Data n S) (sm : s ∈ S.erase 11) : 17^4 ≤ crdPower n s := by
  obtain ⟨ne, mem⟩ := mem_erase.mp sm
  have lo : 17 ≤ s := by
    rcases ctr_cases D mem with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  refine (Nat.pow_le_pow_left lo 4).trans (cin_height D mem ?_)
  by_cases eq : s = 17
  · subst s
    exact cst_lift (cst_even D mem) (by decide : 5 ∣ 17^2+1)
      (cne_avoid D (crd_cover D mem) (by decide) (by decide))
  exact (by decide : 4 ∣ 256).trans (cst_high D s (mem_erase.mpr ⟨eq, sm⟩))

theorem cin_repeated (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    (∏ s ∈ S, cinGain (crdPower n s)) ≤
      (1+(1:ℚ)/11^cinJ a) * (1+1/17^4)^4 := by
  have shape : 11 ∈ S ∧ (S.erase 11).card = 4 := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  have dv : cinJ a ∣ n.factorization 11 := by
    unfold cinJ
    split_ifs with on
    · exact cst_even D shape.1
    by_contra h
    exact on (ha.mpr h)
  have first : cinGain (crdPower n 11) ≤ 1+(1:ℚ)/11^cinJ a := by
    simpa only [Nat.cast_ofNat] using cin_upper_gain (p := 11) (by decide) (cin_height D shape.1 dv)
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

theorem cin_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    arnRatio (anchorForest n S) * arnRatio (crdOutside n S \ S) ≤ cinU a := by
  have le : (2:ℚ)^17 ≤ 2^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) large
  have first : 1+(1:ℚ)/2^padicValNat 2 n ≤ 1+1/2^17 := by
    linarith only [one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^17) le]
  rw [cin_identity D, cinU]
  exact mul_le_mul (mul_le_mul_of_nonneg_left first (by norm_num)) (cin_repeated D ha)
    (prod_nonneg fun _ _ => by unfold cinGain; positivity) (by positivity)

#print axioms cin_upper_gain
#print axioms cin_height
#print axioms cin_four
#print axioms cin_repeated
#print axioms cin_upper

end FiveSeedForest
