import EucalyptusLevels

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000000

variable {n p q a h : ℕ} {S : Finset ℕ}

/-- The exceptional exponent at 11 still sends no factor to any repeated
base on support 53. The common period on the other four bases is 624. -/
theorem euc_eleven (am : a % 4 = 2) (qm : q ∈ crlLabels 53) : ¬q ∣ 11^a+1 := by
  by_cases eq : q = 11
  · subst q
    intro hit
    have dv : 11 ∣ 11^a := dvd_pow_self _ (by omega)
    exact (by decide : ¬11 ∣ 1) ((Nat.dvd_add_iff_right dv).mpr hit)
  have mem : q ∈ (crlLabels 53).erase 11 := mem_erase.mpr ⟨eq, qm⟩
  have table : ∀ p ∈ (crlLabels 53).erase 11, Nat.ModEq p (11^624) 1 ∧
      ∀ j ∈ List.range 624, j % 4 = 2 → ¬ p ∣ 11^j+1 := by decide +kernel
  obtain ⟨period, test⟩ := table q mem
  have step := (period.pow (a/624)).mul_left (11^(a%624))
  rw [←pow_mul, ←pow_add, Nat.mod_add_div, one_pow, mul_one] at step
  intro dv
  exact test (a%624) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega)
    (Nat.modEq_zero_iff_dvd.mp ((step.symm.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dv)))

theorem euc_avoid (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (pm : p ∈ S) (qm : q ∈ S) :
    ¬q ∣ crdPower n p+1 := by
  by_cases ele : p = 11
  · subst p
    by_cases four : 4 ∣ n.factorization 11
    · exact crs_avoid D ((by decide : 256 ∣ 512).trans (cne_bridge D four)) qm
    have ev := cst_even D pm
    exact euc_eleven (a := n.factorization 11) (by omega) (shape ▸ qm)
  exact crs_avoid D ((clv_complete D large).2.2 p (mem_erase.mpr ⟨ele, pm⟩)) qm

theorem euc_safe (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (pm : p ∈ S)
    (qo : q ∈ crdOutside n S) (le : crdPower n p ≤ crdPower n q) :
    Nat.Coprime (crdPower n p+1) (crdPower n q) := by
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp qo).1
  apply (pr.coprime_iff_not_dvd.mpr _).symm.pow_right
  by_cases qm : q ∈ S
  · exact euc_avoid D large shape pm qm
  obtain ⟨eq, _, res⟩ := crl_plain D qo qm
  rw [eq] at le
  intro dvd
  have odd := Nat.odd_iff.mp (crd_odd (crd_cover D pm))
  have both : 2*q ∣ crdPower n p+1 :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : q%2 = 1))).mul_dvd_of_dvd_of_dvd
      (by omega) dvd
  have upper := Nat.le_of_dvd (Nat.succ_pos _) both
  have low := pr.two_le
  omega

noncomputable def eucBig (n : ℕ) (S : Finset ℕ) (h : ℕ) :=
  (crdOutside n S \ S).filter fun q => 2^h ≤ q

/-- Split off the small ordinary primes. Only the large ordinary primes
require a squaring in the Digitalis bound. -/
theorem euc_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (few : (eucBig n S h).card ≤ 11) :
    let P := eucBig n S h
    let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
    1441792 < (4 + m + h * (m - (5 + P.card))) * 2^P.card := by
  intro P m
  let O := crdOutside n S
  let U := S ∪ P
  let J := O \ U
  let x := crdPower n
  let A := aubOdd S (sourceForest n S 2) * ∏ p ∈ J, (x p+1)
  let B := 2^m * ∏ p ∈ J, x p
  obtain ⟨sub, count, _, balance⟩ := crd_range D
  have inc : U ⊆ O := union_subset sub fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have dis : Disjoint S P := disjoint_left.mpr fun _ sm pm =>
    (mem_sdiff.mp (mem_filter.mp pm).1).2 sm
  have card : U.card = 5 + P.card := by
    unfold U
    rw [card_union_of_disjoint dis, show S.card = 5 by rw [shape]; decide]
  have jcard : J.card ≤ m - (5 + P.card) := by
    have eq : J.card + U.card = O.card := card_sdiff_add_card_eq_card inc
    have small : O.card ≤ m := count
    omega
  have pos (p : ℕ) (pm : p ∈ O) : 0 < x p := crd_pos n pm
  have bp : 0 < B := Nat.mul_pos (Nat.two_pow_pos _)
    (prod_pos fun p pm => pos p (mem_sdiff.mp pm).1)
  have eq : A * (∏ p ∈ U, (x p+1)) = B * ∏ p ∈ U, x p := by
    unfold A B
    rw [mul_assoc, mul_assoc (2^m), prod_sdiff inc, prod_sdiff inc]
    exact balance
  have safe (p : ℕ) (_ : p ∈ U) (sm : p ∈ S) (q : ℕ) (qm : q ∈ U) (le : x p ≤ x q) :=
    euc_safe D large shape sm (inc qm) le
  have size : U.card ≤ 16 := by change P.card ≤ 11 at few; omega
  have bound := dgt_bound U x (fun p h => pos p (inc h)) bp size safe eq
  have diff : U \ S = P := by
    ext p
    constructor
    · intro m
      obtain ⟨pm, miss⟩ := mem_sdiff.mp m
      exact (mem_union.mp pm).resolve_left miss
    intro pm
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr pm), fun sm => disjoint_left.mp dis sm pm⟩
  rw [diff] at bound
  have sm : 53 ∈ S := by rw [shape]; decide
  have co : Nat.Coprime (x 53+1) (∏ p ∈ S, x p) :=
    Nat.coprime_prod_right_iff.mpr fun p pm =>
      (((D.repeated p).mp pm).1.coprime_iff_not_dvd.mpr
        (euc_avoid D large shape sm pm)).symm.pow_right _
  have hit : x 53+1 ∣ B * ∏ p ∈ P, x p := by
    apply co.dvd_of_dvd_mul_right
    rw [mul_assoc, mul_comm (∏ p ∈ P, x p), ←prod_union dis, ←eq]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => x p+1) (mem_union.mpr (Or.inl sm))) _
  have pp : 0 < ∏ p ∈ P, x p :=
    prod_pos fun p pm => pos p (inc (mem_union.mpr (Or.inr pm)))
  have lim : (∏ p ∈ J, x p) ≤ (2^h)^(m-(5+P.card)) := by
    calc
      _ ≤ ∏ _p ∈ J, (2:ℕ)^h := by
        apply prod_le_prod'
        intro p pm
        obtain ⟨po, out⟩ := mem_sdiff.mp pm
        have away : p ∉ S := fun t => out (mem_union.mpr (Or.inl t))
        rw [show x p = p from (crl_plain D po away).1]
        exact le_of_not_ge fun big =>
          out (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, away⟩, big⟩)))
      _ = (2^h)^J.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) jcard
  have bu : 16*B ≤ 2^(4+m+h*(m-(5+P.card))) := by
    rw [pow_add, pow_add, pow_mul, mul_assoc]
    exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (2^m) lim)
  have high : 2^1441792 ≤ x 53 := by
    rw [show 1441792 = 11*131072 by decide, pow_mul]
    apply le_trans (Nat.pow_le_pow_left (by decide : 2^11 ≤ 53^2) 131072)
    rw [←pow_mul]
    exact cin_height D sm (euc_level D large sm)
  apply (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
  calc
    2^1441792 < x 53+1 := Nat.lt_succ_of_le high
    _ ≤ B * ∏ p ∈ P, x p := Nat.le_of_dvd (Nat.mul_pos bp pp) hit
    _ ≤ 16*B * (16*B)^(2^P.card-1) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)) bound
    _ = (16*B)^(2^P.card) := by rw [←pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos P.card)]
    _ ≤ (2^(4+m+h*(m-(5+P.card))))^(2^P.card) := Nat.pow_le_pow_left bu _
    _ = _ := (pow_mul _ _ _).symm

#print axioms euc_eleven
#print axioms euc_avoid
#print axioms euc_safe
#print axioms euc_bound

end FiveSeedForest
