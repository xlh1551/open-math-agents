import AstrantiaSharp

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p r : ℕ} {S T : Finset ℕ}

theorem ast_last (rm : r∈T) (free : AstFree (T.erase r))
    (floor : 4027≤r) (small : astSmall (T.erase r)={7,13,127}) :
    (1+1/(2:ℚ)^31)*(2:ℚ)^7/(3*53)<arnRatio T := by
  have sub : ({7,13,127} : Finset ℕ)⊆T.erase r := by
    rw [←small]
    exact filter_subset _ _
  by_cases present : 1663∈T.erase r
  · let E : Finset ℕ := {1663,7,13,127}
    have inc : E⊆T.erase r := insert_subset present sub
    have low : astSmall (T.erase r)⊆E := by rw [small];exact subset_insert _ _
    have skip : ∀ q∈T.erase r \ E,q≠1663 := by
      intro q m eq
      apply (mem_sdiff.mp m).2
      rw [eq]
      exact mem_insert_self ..
    have heads : astHeads E={1663,127} := by unfold E;decide +kernel
    have cut := ast_sharp free inc (ast_rest low) skip heads (Or.inr rfl)
      (by decide : 0<32767) (by decide) (by decide)
    apply lt_of_lt_of_le _ (ast_lower_piece rm inc floor cut)
    unfold E
    norm_num [arnRatio]
  have skip : ∀ q∈T.erase r \ ({7,13,127} : Finset ℕ),q≠1663 := by
    intro q m eq
    exact present (eq ▸ (mem_sdiff.mp m).1)
  have heads : astHeads {7,13,127}={13,127} := by decide +kernel
  have cut := ast_sharp free sub (ast_rest small.subset) skip heads (Or.inl rfl)
    (by decide : 0<3300) (by decide) (by decide)
  apply lt_of_lt_of_le _ (ast_lower_piece rm sub floor cut)
  norm_num [arnRatio]

theorem ast_no_one (m : T∈ascCandidates S p) (cheap : oddCost S T=1) : False := by
  obtain ⟨r,rm,rd,z,zm,res,zd,p31,lo,hi,pay⟩ := ast_price m cheap
  have free := ast_free m rm rd zd pay
  have alt : z=11 ∨ z=17 ∨ z=41 ∨ z=53 := by
    rcases (asc_mem.mp m).2.1 with h|h <;> rw [h] at zm <;>
      simp only [mem_insert,mem_singleton] at zm <;> omega
  obtain ⟨d,lb,ub,lt,le⟩ := ast_ratio m pay p31 alt (ast_half rm lo free)
  have floor : astR z≤r := by unfold astR;split <;> omega
  obtain ⟨small,rfl,rfl⟩ := ast_low rm free floor alt lb ub lt le
  have clash := ast_last rm free (hi rfl) small
  norm_num1 at le clash
  exact clash.not_ge le

theorem ast_result (m : T∈ascCandidates S p) : 2≤oddCost S T := by
  obtain ⟨_,shape,_,_,_,_,_,_,_,_,_,r,rm,_,_,z,zm,_,zd⟩ := asc_mem.mp m
  have zp := asc_base shape (mem_insert_of_mem zm)
  have dv : z∣shiftProduct T := zd.trans (dvd_prod_of_mem (fun i : ℕ => i+1) rm)
  have pos : 0<shiftProduct T := prod_pos (fun _ _ => Nat.succ_pos _)
  have pay : 0<oddCost S T :=
    (zp.factorization_pos_of_dvd pos.ne' dv).trans_le
      (single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) zm)
  by_contra! bad
  exact ast_no_one m (by omega)

#print axioms ast_last
#print axioms ast_no_one
#print axioms ast_result

end FiveSeedForest
