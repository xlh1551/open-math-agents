import ElderberryFiftyThree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- Reuse the common denominator argument, retaining the residue of each entry. -/
theorem emi_ledger {i a : Bool} (L : List (ℕ × ℕ)) (B M : ℕ) (hb : 0 < B)
    (supp : B.primeFactors ⊆ insert 2 (eldA i a))
    (rows : L.all (eldRow i a B) = true)
    (res : L.all (fun z => decide (z.1 % 6 = 2)) = true)
    (asc : (L.map Prod.fst).IsChain (· < ·))
    (total : ((L.map Prod.fst).map (fun y => B/y)).sum = M) :
    ∃ E : Finset ℕ, (∀ y ∈ E, y % 6 = 2 ∧ eldExcluded i a y) ∧
      (∑ y ∈ E, (1:ℚ)/y) = (M:ℚ)/B := by
  let E := (L.map Prod.fst).toFinset
  have ok (y : ℕ) (hy : y ∈ E) : y ∣ B ∧ y % 6 = 2 ∧ eldExcluded i a y := by
    obtain ⟨⟨x,d⟩, hm, hx⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    change x = y at hx
    subst x
    have hr := List.all_eq_true.mp rows (y,d) hm
    simp only [eldRow, decide_eq_true_eq] at hr
    obtain ⟨yp, ye, dv, bad⟩ := hr
    have hmod : y % 6 = 2 := of_decide_eq_true (List.all_eq_true.mp res (y,d) hm)
    refine ⟨dv, hmod, yp, ye, (Nat.primeFactors_mono dv hb.ne').trans supp, ?_⟩
    intro modp big miss pp
    obtain ⟨lo, hi, f⟩ := bad modp big miss
    rcases pp.eq_one_or_self_of_dvd d f with e|e
    · exact lo.ne' e
    exact hi.ne e
  refine ⟨E, fun y hy => (ok y hy).2, ?_⟩
  have num : (∑ y ∈ E, B/y) = M := by
    rw [List.sum_toFinset _ asc.pairwise.nodup]
    exact total
  apply (eq_div_iff (by positivity : (B:ℚ) ≠ 0)).mpr
  rw [sum_mul, ← num, Nat.cast_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [Nat.cast_div_charZero (ok y hy).1, div_mul_eq_mul_div, one_mul]

def emiExtra : List (ℕ × ℕ) := [
  (2106368, 263), (2160224, 13), (2191232, 7), (2225432, 13), (2245496, 5),
  (2257376, 5), (2313278, 37), (2334134, 127), (2348324, 23), (2377892, 149),
  (2382032, 29), (2490368, 11), (2501312, 37), (2537216, 5), (2565266, 5),
  (2576816, 5), (2600048, 233), (2680634, 73), (2704802, 11), (2811392, 11),
  (2883584, 743), (2896256, 5), (2922368, 7), (2957312, 7), (2970308, 829),
  (3012944, 521), (3056192, 191), (3103892, 7), (3131876, 5), (3173798, 11),
  (3195392, 1103), (3255296, 5), (3275294, 7), (3424256, 5), (3439304, 7),
  (3470312, 13), (3473408, 7), (3488672, 29), (3511808, 13), (3543122, 457),
  (3559424, 7), (3575066, 5), (3607298, 23), (3629228, 7), (3674924, 7),
  (3794528, 11), (3921152, 13), (3944312, 7), (3964502, 1201), (3964928, 17),
  (4018256, 5), (4066304, 433), (4170272, 7), (4202264, 13), (4226816, 5),
  (4287488, 43), (4334888, 1481), (4393664, 89), (4456448, 59), (4476032, 7),
  (4590476, 5), (4775936, 5), (4828736, 5), (4840172, 7)]

def emiRows : List (ℕ × ℕ) :=
  (eldRowsFiftyThree.filter fun z => decide (z.1 % 6 = 2)) ++ emiExtra

theorem emi_support :
    Nat.primeFactors 2968280861441138223074961371693056 ⊆ insert 2 (eldA false false) := by
  rw [show 2968280861441138223074961371693056 = (2:ℕ)^21 * 11^6 * 17^4 * 19^4 * 53^3 * 79^3 by decide]
  repeat' rw [Nat.primeFactors_mul (by decide) (by decide)]
  repeat' rw [Nat.primeFactors_prime_pow (by decide) (by decide)]
  decide

theorem emi_rows : emiRows.all (eldRow false false 2968280861441138223074961371693056) = true := by
  decide +kernel

theorem emi_residues : emiRows.all (fun z => decide (z.1 % 6 = 2)) = true := by
  decide +kernel

theorem emi_order : (emiRows.map Prod.fst).IsChain (· < ·) := by
  decide +kernel

theorem emi_sum :
    ((emiRows.map Prod.fst).map (fun y => 2968280861441138223074961371693056/y)).sum = 2338671518924450422579534540604859 := by
  decide +kernel

theorem emi_excess :
    ∃ E : Finset ℕ, (∀ y ∈ E, y % 6 = 2 ∧ eldExcluded false false y) ∧
      (40270444577/51093918720 : ℚ) - (∑ y ∈ E, (1:ℚ)/y) ≤ 2776/10000000 := by
  obtain ⟨E, good, eq⟩ := emi_ledger emiRows _ _ (by decide : 0 < 2968280861441138223074961371693056)
    emi_support emi_rows emi_residues emi_order emi_sum
  refine ⟨E, good, ?_⟩
  rw [eq]
  norm_num

#print axioms emi_ledger
#print axioms emi_support
#print axioms emi_rows
#print axioms emi_residues
#print axioms emi_order
#print axioms emi_sum
#print axioms emi_excess

end FiveSeedForest
