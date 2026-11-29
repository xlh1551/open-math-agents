import FiveNoFiveSupply
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace FiveNoFive
open Finset

theorem finite_geom (b : ℕ) (big : 2≤b) (m : ℕ) :
    ∑i∈range m,(1/(b:ℚ))^i ≤ (b:ℚ)/(b-1) := by
  have bp : (0:ℚ)<b := by exact_mod_cast (by omega : 0<b)
  have den : (0:ℚ)<b-1 := by
    have h : (2:ℚ)≤b := by exact_mod_cast big
    linarith
  induction m with
  | zero => simp;positivity
  | succ m ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ',←mul_sum]
    have h := mul_le_mul_of_nonneg_left ih (by positivity : (0:ℚ)≤1/b)
    have eq : (1/(b:ℚ))*(b/(b-1))+1=b/(b-1) := by field_simp;ring
    rw [pow_zero,←eq]
    linarith

theorem smooth_mass (U B : Finset ℕ) (base : ∀b∈B,2≤b)
    (supp : ∀u∈U,u≠0 ∧ u.primeFactors⊆B) :
    ∑u∈U,1/(u:ℚ) ≤ ∏b∈B,(b:ℚ)/(b-1) := by
  classical
  let m := U.sup id + 1
  let f (u : ℕ) (b : B) := u.factorization b.val
  have within (u : ℕ) (um : u∈U) (b : B) : f u b<m := by
    have le := Nat.factorization_le_of_le_pow (p:=b.val) (b:=u) (n:=u) (show u ≤ b.val^u from
      (Nat.lt_two_pow_self (n:=u)).le.trans (Nat.pow_le_pow_left (base b b.property) _))
    have top : u≤U.sup id := le_sup (f:=id) um
    dsimp [f,m]; omega
  have recover (u : ℕ) (um : u∈U) : ∏b : B,b.val^(f u b)=u := by
    rw [prod_coe_sort (s:=B) (f:=fun b : ℕ => b^u.factorization b)]
    symm
    apply (Nat.prod_primeFactors_pow_factorization (supp u um).1).trans
    apply prod_subset (supp u um).2
    intro b hb nb
    have z : u.factorization b=0 := Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using nb)
    simp [z]
  let H := Fintype.piFinset (fun _ : B => range m)
  let w (g : B → ℕ) := ∏b : B,(1/(b.val:ℚ))^(g b)
  have weights (u : ℕ) (um : u∈U) : w (f u)=1/(u:ℚ) := by
    change (∏b : B,(1/(b.val:ℚ))^(f u b))=_
    simp only [one_div,inv_pow,Finset.prod_inv_distrib]
    congr 1
    exact_mod_cast recover u um
  have inc : U.image f⊆H := by
    rintro g gm
    obtain ⟨u,um,rfl⟩ := mem_image.mp gm
    exact Fintype.mem_piFinset.mpr (fun b => mem_range.mpr (within u um b))
  have inj : Set.InjOn f U := by
    intro u um v vm eq
    rw [←recover u um,←recover v vm,eq]
  calc ∑u∈U,1/(u:ℚ) = ∑g∈U.image f,w g := by rw [sum_image inj];exact sum_congr rfl (fun u um => (weights u um).symm)
       _ ≤ ∑g∈H,w g := sum_le_sum_of_subset_of_nonneg inc fun g _ _ => by dsimp [w];positivity
       _ = ∏b : B,∑i∈range m,(1/(b.val:ℚ))^i := (Finset.prod_univ_sum _ _).symm
       _ ≤ ∏b : B,(b.val:ℚ)/(b.val-1) := by
         apply prod_le_prod (fun _ _ => by positivity)
         intro b _
         exact finite_geom b (base b b.property) m
       _ = _ := prod_coe_sort (s:=B) (f:=fun b : ℕ => (b:ℚ)/(b-1))
end FiveNoFive
