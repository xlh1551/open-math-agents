import ArnicaBalance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n F r b : ℕ} {S T : Finset ℕ}

def arnRatio (T : Finset ℕ) := ∏ r∈T,(r:ℚ)/(r+1)

theorem arn_upper (T : Finset ℕ) : arnRatio T≤1 := by
  unfold arnRatio
  exact prod_le_one (fun _ _ => by positivity)
    (fun _ _ => (div_le_one (by positivity)).mpr (by linarith))

theorem arn_single (m : r∈T) : arnRatio T≤(r:ℚ)/(r+1) := by
  unfold arnRatio
  have h := prod_le_prod_of_subset_of_le_one (f:=fun i : ℕ => (i:ℚ)/(i+1))
    (singleton_subset_iff.mpr m) (fun _ _ => by positivity)
    (fun _ _ _ => (div_le_one (by positivity)).mpr (by linarith))
  rwa [prod_singleton] at h

theorem arn_deficit_bound (D : Data n S) (sub : T⊆ordinary n S) :
    1-arnRatio T≤2*∑ r∈arn_terminals T,arn_weight r :=
  (arn_deficit T (fun _ m =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (sub m)).1).one_lt)).trans (arn_forest_weight_le D sub)

theorem arn_no_three (D : Data n S) (no : ¬3∣F) :
    3∉forest (ordinary n S) F := by
  intro m
  rcases seed_or_parent m with hit|⟨r,_,edge⟩
  · exact no hit
  have dv := edge.2.2
  have ne : r≠3 := by omega
  have mod := ordinary_mod_three D edge.1 ne
  omega

theorem arn_form (D : Data n S) (no : ¬3∣F)
    (zero : ∀ s∈S,charge (forest (ordinary n S) F) s=0)
    (m : r∈arn_terminals (forest (ordinary n S) F)) :
    ∃ v : ℕ,3≤v ∧ Odd v ∧ r+1=2^v := by
  let v := (r+1).factorization 2
  have rv : r+1=2^v := arn_terminals_are_mersenne D zero m
  have rm := (mem_filter.mp m).1
  have rp := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp rm).1).1
  have ne : r≠3 := fun h => arn_no_three D no (h ▸ rm)
  have big : 3≤v := by
    have := rp.two_le
    by_contra! lt
    by_cases vt : v=2
    · rw [vt] at rv
      omega
    have low := Nat.pow_le_pow_right (by decide : 0<2) (show v≤1 by omega)
    omega
  have odd : Odd v := by
    apply Nat.odd_iff.mpr
    by_contra h
    have even : v=2*(v/2) := by omega
    have same := (show Nat.ModEq 3 (2^2) 1 by decide).pow (v/2)
    rw [←pow_mul,←even,one_pow,←rv] at same
    change (r+1)%3=1 at same
    have := ordinary_mod_three D (mem_filter.mp rm).1 ne
    omega
  exact ⟨v,big,odd,rv⟩

-- A leaf of exponent three contributes 1/6. The remainder contributes
-- at most 1/21 by the odd exponent series, without an abundance bound.
theorem arn_half (D : Data n S) (no : ¬3∣F)
    (zero : ∀ s∈S,charge (forest (ordinary n S) F) s=0) :
    1/2<arnRatio (forest (ordinary n S) F) := by
  let W := forest (ordinary n S) F
  let L := arn_terminals W
  have forms : ∀ r∈L.erase 7,∃ v : ℕ,3<v ∧ Odd v ∧ r+1=2^v := by
    intro r rm
    obtain ⟨ne,m⟩ := mem_erase.mp rm
    obtain ⟨v,big,odd,rv⟩ := arn_form D no zero m
    refine ⟨v,?_,odd,rv⟩
    by_contra! lt
    rw [show v=3 by omega] at rv
    omega
  have series := arn_odd_leaf_series (by decide : 3≤(3:ℕ)) ⟨1,rfl⟩ forms
  norm_num1 at series
  have loss : (∑ r∈L,arn_weight r)≤(∑ r∈L.erase 7,arn_weight r)+1/6 := by
    by_cases m : 7∈L
    · have exactSum := sum_erase_add _ arn_weight m
      rw [show arn_weight 7=1/6 by norm_num [arn_weight]] at exactSum
      exact exactSum.ge
    rw [erase_eq_of_notMem m]
    linarith
  have upper : 1-arnRatio W≤2*∑ r∈L,arn_weight r := arn_deficit_bound D (filter_subset _ _)
  change 1/2<arnRatio W
  linarith

#print axioms arn_upper
#print axioms arn_single
#print axioms arn_deficit_bound
#print axioms arn_no_three
#print axioms arn_form
#print axioms arn_half

end FiveSeedForest
