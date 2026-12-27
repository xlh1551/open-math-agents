import EchinopsRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem ecp_integer {w : ℚ} (wp : 0 < w) (V : Finset ℕ) (x : ℕ → ℕ)
    (pos : ∀ p ∈ V, 0 < x p) (id : w * (∏ p ∈ V, cinGain (x p)) = 1) :
    ∃ A : ℕ, A * (∏ p ∈ V, (x p+1)) = w.den * ∏ p ∈ V, x p := by
  refine ⟨w.num.natAbs, ?_⟩
  have nn : (w.num.natAbs:ℚ) = w.num := by
    rw [←Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr wp).le]
  have val : (w.num.natAbs:ℚ)/w.den = w := by rw [nn, Rat.num_div_den]
  have den : 0 < (w.den:ℚ) := by exact_mod_cast w.den_pos
  have prod : 0 < ∏ p ∈ V, (x p:ℚ) := prod_pos fun p pm => by exact_mod_cast pos p pm
  unfold cinGain at id
  rw [prod_div_distrib, ←val, div_mul_div_comm, div_eq_iff (mul_pos den prod).ne', one_mul] at id
  exact_mod_cast id

theorem ecp_cancel {U r : ℚ} (D : Data n S) (rp : 0 < r) (up : 0 < U)
    (eq : r * arnRatio (deuBig n S) = U * ∏ s ∈ cynH S b, cinGain (crdPower n s)) :
    ∃ A : ℕ, A * (∏ p ∈ cynH S b ∪ deuBig n S, (crdPower n p+1)) =
      (U/r).den * ∏ p ∈ cynH S b ∪ deuBig n S, crdPower n p := by
  let H := cynH S b
  let P := deuBig n S
  let F := fun p => cinGain (crdPower n p)
  have dis : Disjoint H P := disjoint_left.mpr fun _ hm pm =>
    (mem_sdiff.mp (mem_filter.mp pm).1).2 (cyn_sub S b hm)
  have cancel : (∏ p ∈ P, F p) * arnRatio P = 1 := by
    unfold arnRatio
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro p pm
    obtain ⟨po, out⟩ := mem_sdiff.mp (mem_filter.mp pm).1
    obtain ⟨same, pr, _⟩ := crl_plain D po out
    have pos := pr.pos
    unfold F cinGain
    rw [same]
    field_simp
  apply ecp_integer (div_pos up rp) _ _ (fun p pm => crd_pos n (deu_sub D b pm))
  change U/r * (∏ p ∈ H ∪ P, F p) = 1
  rw [prod_union dis, ←mul_assoc, div_mul_eq_mul_div, ←eq, mul_div_cancel_left₀ _ rp.ne', mul_comm]
  exact cancel

theorem ecp_coarse {W : Finset ℕ} {k l : ℕ} (count : W.card ≤ k)
    (lo : ∀ q ∈ W, l ≤ q) : ((l:ℚ)/(l+1))^k ≤ arnRatio W := by
  have le : (l:ℚ)/(l+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  apply le_trans (pow_le_pow_of_le_one (by positivity) le count)
  rw [←prod_const]
  apply prod_le_prod (fun _ _ => by positivity)
  intro p pm
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have cast : (l:ℚ) ≤ p := by exact_mod_cast lo p pm
  linarith only [cast]

theorem ecp_refined {d : ℕ} (count : (deuBig n S).card ≤ d+9)
    (ten : 10 ≤ ((deuBig n S).filter fun q => 2^20 < q).card) :
    1 ≤ d ∧ (58000/58001:ℚ)^(d-1)*(1048576/1048577)^10 ≤ arnRatio (deuBig n S) := by
  let P := deuBig n S
  obtain ⟨Z, sub, sz⟩ := exists_subset_card_eq ten
  have inc : Z ⊆ P := sub.trans (filter_subset _ _)
  have total : (P \ Z).card + Z.card = P.card := card_sdiff_add_card_eq_card inc
  change P.card ≤ d+9 at count
  have high : (1048576/1048577:ℚ)^10 ≤ arnRatio Z := by
    have le (q : ℕ) (qm : q ∈ Z) : 1048576 ≤ q :=
      le_of_lt (show 1048576 < q from (mem_filter.mp (sub qm)).2)
    simpa only [Nat.cast_ofNat, show (1048576:ℚ)+1 = 1048577 by norm_num] using
      ecp_coarse sz.le le
  have mid : (58000/58001:ℚ)^(d-1) ≤ arnRatio (P \ Z) := by
    have le (q : ℕ) (qm : q ∈ P \ Z) : 58000 ≤ q := (mem_filter.mp (mem_sdiff.mp qm).1).2
    simpa only [Nat.cast_ofNat, show (58000:ℚ)+1 = 58001 by norm_num] using
      ecp_coarse (show (P \ Z).card ≤ d-1 by omega) le
  refine ⟨by omega, ?_⟩
  apply le_trans (mul_le_mul mid high (by positivity) (prod_nonneg fun _ _ => by positivity))
  exact (prod_sdiff (f := fun q : ℕ => (q:ℚ)/(q+1)) inc).le

/-- The small outside primes must pass both the unadjusted dyadic budget and
a stronger ratio check whenever the reduced denominator is small enough. -/
theorem ecp_tests (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    ecpTests b (chvVector (sourceForest n S 2) 53) (csmW n S b (deuBig n S)) := by
  let T := sourceForest n S 2
  let v := chvVector T 53
  let m := padicValNat 2 n+1-charge T 2
  let U := ecpU b m (aubOdd S T)
  let G := ∏ s ∈ cynH S b, cinGain (crdPower n s)
  let P := deuBig n S
  let X := csmW n S b P
  let r := arnRatio X
  let c := ∑ q ∈ X, branchCost q
  let d := m - (if b then 20 else 14) - c
  obtain ⟨shape,ha⟩ := cyt_cases D large cost hb
  have ht : (53:ℕ) = 41 ∨ 53 = 53 := Or.inr rfl
  have size : oddCost (crlLabels 53) T = oddCost S T := by rw [←shape]
  have prod : chvProduct 53 v = aubOdd (crlLabels 53) T := (cfv_expand ht T size).2.1
  rw [←shape] at prod
  have index : m = Nat.log2 (aubOdd S T)+1 := chv_index D
  change ecpTests b v X
  dsimp only [ecpTests]
  rw [prod, ←index]
  have budget : c + (if b then 6 else 0) + (5 + P.card) ≤ m := ecp_budget D hb
  have nine : 9 ≤ P.card := dgt_nine D large ha hb shape (cyt_window D large cost).2
  have fit : c + (if b then 20 else 14) ≤ m := by split_ifs at * <;> omega
  have count : P.card ≤ d+9 := by unfold d; split_ifs at * <;> omega
  have up : 0 < U := by
    have pos : 0 < aubOdd S T := lt_of_lt_of_le (by positivity) (crs_limits D T).1
    unfold U ecpU
    split <;> positivity
  have eq : r * arnRatio P = U * G := ecp_ratio D ha hb
  obtain ⟨strict, upper⟩ : 1 < G ∧ G ≤ 1+1/2^500 := ecp_gain D large hb
  have nn : 0 ≤ r := prod_nonneg fun _ _ => by positivity
  have lo : U < r := calc
    _ < U * G := lt_mul_of_one_lt_right up strict
    _ = r * arnRatio P := eq.symm
    _ ≤ r := mul_le_of_le_one_right nn (arn_upper P)
  have hi : r * arnRatio P ≤ U * (1+1/2^500) :=
    eq.le.trans (mul_le_mul_of_nonneg_left upper up.le)
  have floor : (58000/58001:ℚ)^(d+9) ≤ arnRatio P := by
    have le (q : ℕ) (qm : q ∈ P) : 58000 ≤ q := (mem_filter.mp qm).2
    simpa only [Nat.cast_ofNat, show (58000:ℚ)+1 = 58001 by norm_num] using ecp_coarse count le
  refine ⟨fit, lo, (mul_le_mul_of_nonneg_left floor nn).trans hi, ?_⟩
  intro small
  obtain ⟨A, exactEq⟩ := ecp_cancel (b := b) D (up.trans lo) up eq
  have ten := ecp_ten D large hb shape (U/r).den_pos count small exactEq
  obtain ⟨one, strong⟩ := ecp_refined count ten
  refine ⟨one, ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left strong nn).trans hi

#print axioms ecp_integer
#print axioms ecp_cancel
#print axioms ecp_coarse
#print axioms ecp_refined
#print axioms ecp_tests

end FiveSeedForest
