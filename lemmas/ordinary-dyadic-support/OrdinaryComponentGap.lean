import OrdinaryUnitaryComponents
namespace OrdinaryDyadicSupport
open Finset
set_option maxHeartbeats 1200000

def prefixNumerator (S : Finset ℕ) := ∏q∈S,(q+1)

/-- Uniformly bounded repeated-prime count prevents a gap after any proper
prefix of arbitrary unitary components, measured in the actual prime powers. -/
theorem next_component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rank : (repeatedSupport n).card ≤ r) {S : Finset ℕ} (sub : S ⊆ components n)
    (more : (components n \ S).Nonempty) :
    ∃q∈components n \ S, q ≤ 2^(componentCutoff r (4*prefixNumerator S))+1 := by
  classical
  let R := components n \ S
  let U := prefixNumerator S
  let W := ∏q∈S,q
  let J := componentCutoff r (4*U)
  let M : ℚ := ∏q∈R,(1+1/(q:ℚ))
  have subR : R⊆components n := sdiff_subset
  have Upos : 0<U := prod_pos (fun q _ => Nat.succ_pos _)
  have Wpos : 0<W := prod_pos (fun q qm => component_pos (sub qm))
  have uq : 0<(U:ℚ) := by exact_mod_cast Upos
  have wq : 0<(W:ℚ) := by exact_mod_cast Wpos
  have mgt : 1<M := by
    change 1<∏q∈R,(1+1/(q:ℚ))
    calc 1 = ∏_p∈R,(1:ℚ) := (prod_const_one ..).symm
         _ < _ := by
           apply prod_lt_prod_of_nonempty (fun p pm => by norm_num) _ more
           intro p pm
           have h : 0<(p:ℚ) := by exact_mod_cast component_pos (subR pm)
           exact lt_add_of_pos_right (1:ℚ) (one_div_pos.mpr h)
  have bal : (U:ℚ)*M=2*W := by
    have all := component_mass hn
    rw [←prod_sdiff sub] at all
    have val : (∏q∈S,(1+1/(q:ℚ))) = (U:ℚ)/W := by
      dsimp only [U,W,prefixNumerator]
      push_cast
      rw [←prod_div_distrib]
      apply prod_congr rfl
      intro p pm
      have pn : (p:ℚ)≠0 := by exact_mod_cast (component_pos (sub pm)).ne'
      field_simp
    rw [val] at all
    change M*((U:ℚ)/W)=2 at all
    field_simp at all
    linear_combination all
  have strict : U<2*W := by
    have h := mul_lt_mul_of_pos_left mgt uq
    rw [mul_one,bal] at h
    exact_mod_cast h
  have gap : (U:ℚ)+1≤2*W := by exact_mod_cast Nat.succ_le_of_lt strict
  by_contra! high
  have tails := component_tail hn rank (D:=4*U) (by positivity) (j:=J) le_rfl
  have sr : R⊆above (components n) J := fun p pm => mem_filter.mpr ⟨subR pm,high p pm⟩
  have sum := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => 1/(q:ℚ)) sr (by intros;positivity)).trans tails.le
  have dp : 0<(4:ℚ)*U := by positivity
  have u1 : 1≤(U:ℚ) := by exact_mod_cast Upos
  push_cast at sum
  have near := product_near_one R (fun q qm => component_pos (subR qm)) sum
    (by apply (div_le_iff₀ dp).mpr;linarith)
  change M ≤ 1+2*(1/(4*(U:ℚ))) at near
  have u := mul_le_mul_of_nonneg_left near uq.le
  rw [bal] at u
  have eval : (U:ℚ)*(1+2*(1/(4*(U:ℚ))))=U+1/2 := by field_simp;ring
  rw [eval] at u
  linarith

#print axioms next_component
end OrdinaryDyadicSupport
