import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OddFiveSeeds

private theorem product_deficit (s : Finset ℕ) (f : ℕ → ℝ)
    (nonneg : ∀ j ∈ s, 0≤f j) (cap : ∀ j ∈ s, f j≤1) :
    1-∑ j∈s,f j ≤ ∏ j∈s,(1-f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    have hj := nonneg j (Finset.mem_insert_self ..)
    have hj' := cap j (Finset.mem_insert_self ..)
    have z := fun k hk => nonneg k (Finset.mem_insert_of_mem hk)
    have b := ih z (fun k hk => cap k (Finset.mem_insert_of_mem hk))
    have bp := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hj')
    rw [Finset.sum_insert h,Finset.prod_insert h]
    nlinarith only [bp,mul_nonneg hj (Finset.sum_nonneg z)]

/-- A numerical lower bound valid for any finite subset of the odd positive
indices. It suffices for a cyclotomic argument at complex modulus √2. -/
theorem odd_damping_product (s : Finset ℕ) (odd : ∀ j∈s, Odd j) :
    (1:ℝ)/16 < ∏ j∈s,(1-(71/100:ℝ)^j) := by
  let x : ℝ := 71/100
  have x0 : 0≤x := by norm_num [x]
  have x1 : x≤1 := by norm_num [x]
  let T := s.filter (fun j => 5≤j)
  let M := max 5 (s.sup id + 1)
  have sub : T ⊆ Finset.Ico 5 M := by
    intro j hj
    obtain ⟨mem,lo⟩ := Finset.mem_filter.mp hj
    have z := Finset.le_sup (f:=id) mem
    exact Finset.mem_Ico.mpr ⟨lo,by dsimp [M]; change j ≤ s.sup id at z; omega⟩
  have tail := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j=>x^j) sub (fun _ _ _ => pow_nonneg x0 _)
  have geom := geom_sum_Ico_mul_neg x (show 5≤M from le_max_left ..)
  have non : 0 ≤ x^M := pow_nonneg x0 _
  have tsum : ∑ j∈T,x^j ≤ x^5/(1-x) := by
    apply (le_div_iff₀ (by norm_num [x] : 0<1-x)).mpr
    exact (mul_le_mul_of_nonneg_right tail (sub_nonneg.mpr x1)).trans (by rw [geom]; linarith)
  have td := product_deficit T (fun j=>x^j) (fun _ _ => pow_nonneg x0 _) (fun _ _ => pow_le_one₀ x0 x1)
  have lo : 1-x^5/(1-x) ≤ ∏ j∈T,(1-x^j) := by linarith only [tsum,td]
  have ins : s ⊆ insert 1 (insert 3 T) := by
    intro j hj
    have oj := Nat.odd_iff.mp (odd j hj)
    simp only [Finset.mem_insert]
    by_cases small : 5≤j
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hj,small⟩))
    · omega
  have pn (j : ℕ) : 0≤1-x^j := sub_nonneg.mpr (pow_le_one₀ x0 x1)
  have m := Finset.prod_le_prod_of_subset_of_le_one (f:=fun j=>1-x^j) ins
    (fun j _ => pn j) (fun j _ _ => sub_le_self _ (pow_nonneg x0 j))
  have n3 : 3∉T := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have n1 : 1∉insert 3 T := by
    intro h
    rcases Finset.mem_insert.mp h with eq|mem
    · omega
    · have := (Finset.mem_filter.mp mem).2; omega
  rw [Finset.prod_insert n1,Finset.prod_insert n3] at m
  apply lt_of_lt_of_le _ m
  calc (1:ℝ)/16 < (1-x^1)*((1-x^3)*(1-x^5/(1-x))) := by norm_num [x]
       _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo (pn 3)) (pn 1)

#print axioms odd_damping_product
end OddFiveSeeds
