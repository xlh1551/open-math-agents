import AubrietaProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

def aubOdd (S T : Finset ℕ) := ∏ s∈S,s^charge T s

theorem aub_split_pay (m : T∈ascCandidates S p) :
    ascPay S T=2^charge T 2*aubOdd S T := by
  have shape := (asc_mem.mp m).2.1
  have no2 : 2∉S := by rcases shape with h|h <;> rw [h] <;> decide
  exact prod_insert no2

theorem aub_range (m : T∈ascCandidates S p) :
    11^oddCost S T≤aubOdd S T ∧ aubOdd S T≤79^oddCost S T := by
  have shape := (asc_mem.mp m).2.1
  have range : ∀ s∈S,11≤s ∧ s≤79 := by
    intro s sm
    rcases shape with h|h <;> rw [h] at sm <;>
      simp only [mem_insert,mem_singleton] at sm <;> omega
  unfold oddCost aubOdd
  rw [←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum]
  exact ⟨prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun s sm => Nat.pow_le_pow_left (range s sm).1 _),
    prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun s sm => Nat.pow_le_pow_left (range s sm).2 _)⟩

theorem aub_exact (m : T∈ascCandidates S p) :
    arnRatio T=((2:ℚ)^p+1)/(3*(aubOdd S T:ℚ)*2^charge T 2) := by
  have pos : 0<aubOdd S T :=
    lt_of_lt_of_le (by positivity) (aub_range m).1
  apply (eq_div_iff (by positivity)).mpr
  rw [←mul_assoc]
  exact ast_exact m (aub_split_pay m)

theorem aub_interval (m : T∈ascCandidates S p) (big : 3≤b) (odd : Odd b) :
    let D := aubSmall T b
    let x := ((2:ℚ)^p+1)/(3*(aubOdd S T:ℚ)*2^charge T 2)
    arnRatio D*(1-aubLoss S T D b)≤x ∧ x≤arnRatio D := by
  intro D x
  have sub : D⊆T := filter_subset _ _
  obtain ⟨lo,hi⟩ := aub_bound m big odd
  have eq : x=arnRatio D*arnRatio (T \ D) := (aub_exact m).symm.trans (ast_piece sub)
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left lo (ast_nonneg D),
    mul_le_of_le_one_right (ast_nonneg D) hi⟩

theorem aub_shorten {a : ℕ} (div : shiftProduct (aubSmall T b)∣2^j*(a*(∏ q∈aubSmall T b,q))) :
    let D := aubSmall T b
    shiftProduct D∣2^(b*D.card)*(a*(∏ q∈D,q)) := by
  intro D
  apply ast_short div (prod_pos fun _ _ => Nat.succ_pos _)
  calc
    _ ≤ ∏ _q∈D,(2:ℕ)^b :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun q qm => (mem_filter.mp qm).2)
    _ = 2^(b*D.card) := by rw [prod_const,pow_mul]

theorem aub_capacity (m : T∈ascCandidates S p) (b : ℕ) :
    let D := aubSmall T b
    shiftProduct D∣2^(b*D.card)*(aubOdd S T*(∏ q∈D,q)) := by
  intro D
  have div : shiftProduct D∣ascPay S T*(∏ q∈D,q) := aub_cap m b
  rw [aub_split_pay m,mul_assoc] at div
  exact aub_shorten div

#print axioms aub_split_pay
#print axioms aub_range
#print axioms aub_exact
#print axioms aub_interval
#print axioms aub_shorten
#print axioms aub_capacity

end FiveSeedForest
