import AnagallisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- The two halves of the powerset, with and without p.
theorem andm_split {p : ℕ} {S : Finset ℕ} (hp : p∉S) (f : Finset ℕ → ℚ) :
    (∑ A∈(insert p S).powerset, f A) =
    (∑ A∈S.powerset, f A) + ∑ A∈S.powerset, f (insert p A) := by
  have disj : Disjoint S.powerset (S.powerset.image (insert p)) := by
    apply disjoint_left.mpr
    intro A hA h
    obtain ⟨B,_,rfl⟩ := mem_image.mp h
    exact hp (mem_powerset.mp hA (mem_insert_self p B))
  rw [powerset_insert, sum_union disj, sum_image]
  intro A hA B hB eq
  have ea : p∉A := fun h => hp (mem_powerset.mp hA h)
  have eb : p∉B := fun h => hp (mem_powerset.mp hB h)
  simpa only [erase_insert ea,erase_insert eb] using congrArg (fun T : Finset ℕ => T.erase p) eq

theorem andm_moment (f c : ℕ → ℚ) (fn : ∀ p,0≤f p) (cn : ∀ p,0≤c p)
    (S : Finset ℕ) :
    (∑ A∈S.powerset,(∏ p∈A,f p)*(∑ p∈A,c p)) ≤
    (∏ p∈S,(1+f p))*(∑ p∈S,f p*c p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have part :
        (∑ A∈S.powerset,(∏ q∈insert p A,f q)*(∑ q∈insert p A,c q)) =
        f p*c p*(∏ q∈S,(1+f q)) + f p*(∑ A∈S.powerset,(∏ q∈A,f q)*(∑ q∈A,c q)) := by
      rw [prod_one_add, mul_sum, mul_sum, ←sum_add_distrib]
      apply sum_congr rfl
      intro A hA
      have pa : p∉A := fun h => hp (mem_powerset.mp hA h)
      rw [prod_insert pa, sum_insert pa]
      ring
    rw [andm_split hp, part, prod_insert hp, sum_insert hp]
    have np (q : ℕ) : 0≤1+f q := add_nonneg (by norm_num) (fn q)
    have pos : 0≤∏ q∈S,(1+f q) := prod_nonneg fun q _ => np q
    have err := mul_nonneg (mul_nonneg (sq_nonneg (f p)) (cn p)) pos
    linarith only [mul_le_mul_of_nonneg_left ih (np p),err]

theorem andm_truncate (f : ℕ → ℚ) (c : ℕ → ℕ) (fn : ∀ p,0≤f p)
    (S : Finset ℕ) {b : ℕ} (bp : 0<b)
    (small : (∑ p∈S,f p*(c p:ℚ)) ≤ (b:ℚ)) :
    (∏ p∈S,(1+f p)) ≤ 2*(∑ A∈S.powerset with (∑ p∈A,c p) ≤ 2*b, ∏ p∈A,f p) := by
  have m := andm_moment f (fun p => (c p:ℚ)) fn (fun p => Nat.cast_nonneg _) S
  have pn : 0≤∏ p∈S,(1+f p) :=
    prod_nonneg fun p _ => add_nonneg (by norm_num) (fn p)
  have total :
      2*(b:ℚ)*(∏ p∈S,(1+f p)) ≤
        2*(b:ℚ)*(∑ A∈S.powerset with (∑ p∈A,c p) ≤ 2*b, ∏ p∈A,f p) +
        (∑ A∈S.powerset,(∏ p∈A,f p)*(∑ p∈A,(c p:ℚ))) := by
    rw [prod_one_add, sum_filter, mul_sum, mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro A _
    have wn : 0≤∏ p∈A,f p := prod_nonneg fun p _ => fn p
    by_cases ca : (∑ p∈A,c p) ≤ 2*b
    · rw [if_pos ca]
      exact le_add_of_nonneg_right (mul_nonneg wn (sum_nonneg fun _ _ => Nat.cast_nonneg _))
    rw [if_neg ca, mul_zero, zero_add, mul_comm]
    apply mul_le_mul_of_nonneg_left _ wn
    exact_mod_cast le_of_not_ge ca
  apply le_of_mul_le_mul_left _ (show 0<(b:ℚ) by exact_mod_cast bp)
  linarith only [total,m,mul_le_mul_of_nonneg_left small pn]

#print axioms andm_split
#print axioms andm_moment
#print axioms andm_truncate

end FiveSeedForest
