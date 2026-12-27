import AmaryllisFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

theorem amy_column {M A p : ℕ} (pp : 0<p)
    (bound : (∑ k∈Icc 1 (A/p),amyF M k) ≤ 2*((A/p:ℕ):ℚ)) :
    (∑ n∈Icc 1 A, if p∣n then (2/(p:ℚ))*amyF M (n/p) else 0) ≤
      ((1:ℚ)/(p:ℚ)^2)*(4*(A:ℚ)) := by
  let multiples := (Icc 1 A).filter fun n => p∣n
  let quotient (n : ℕ) := n/p
  have inject : Set.InjOn quotient (multiples : Set ℕ) := by
    intro n hn m hm same
    have nd := (mem_filter.mp (show n∈multiples from hn)).2
    have md := (mem_filter.mp (show m∈multiples from hm)).2
    calc
      n = (n/p)*p := (Nat.div_mul_cancel nd).symm
      _ = (m/p)*p := congrArg (·*p) same
      _ = m := Nat.div_mul_cancel md
  have sub : multiples.image quotient ⊆ Icc 1 (A/p) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨mem,nd⟩ := mem_filter.mp hn
    obtain ⟨np,top⟩ := mem_Icc.mp mem
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le pp).mpr ?_, Nat.div_le_div_right top⟩
    simpa only [one_mul] using Nat.le_of_dvd np nd
  have compare : (∑ n∈multiples, amyF M (n/p)) ≤ ∑ k∈Icc 1 (A/p), amyF M k := by
    change (∑ n∈multiples, amyF M (quotient n)) ≤ _
    rw [← sum_image (f:=amyF M) inject]
    exact sum_le_sum_of_subset_of_nonneg sub fun k _ _ => zero_le_one.trans (amy_one M k)
  have pq : (0:ℚ)<(p:ℚ) := by exact_mod_cast pp
  have scale : (0:ℚ)≤2/(p:ℚ) := by positivity
  have floor : ((A/p:ℕ):ℚ)≤(A:ℚ)/(p:ℚ) := by
    apply (le_div_iff₀ pq).mpr
    exact_mod_cast Nat.div_mul_le_self A p
  calc
    _ = (2/(p:ℚ))*(∑ n∈multiples, amyF M (n/p)) := by
      rw [← sum_filter (fun n : ℕ => p∣n) (fun n => (2/(p:ℚ))*amyF M (n/p)), mul_sum]
    _ ≤ (2/(p:ℚ))*(2*((A/p:ℕ):ℚ)) := mul_le_mul_of_nonneg_left (compare.trans bound) scale
    _ ≤ (2/(p:ℚ))*(2*((A:ℚ)/(p:ℚ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left floor (by norm_num)) scale
    _ = _ := by
      field_simp [ne_of_gt pq]
      ring

#print axioms amy_column

end FiveSeedForest
