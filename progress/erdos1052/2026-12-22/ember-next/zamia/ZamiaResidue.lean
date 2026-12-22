import ZamiaInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zamia_residue (bad : PoppyBad e d) : e%6=1 := by
  obtain ⟨n,S,D,_,rfl,_⟩ := bad
  exact D.residue

theorem zamia_restrict (E N : ℕ) :
    (zamiaInterval E N).card ≤ (zamiaIndices (E+(7-E%6)%6) 6 ((N+5)/6)).card := by
  apply card_le_card_of_injOn (fun e => (e-E)/6)
  · intro e he
    obtain ⟨mem,d,bad⟩ := mem_filter.mp he
    obtain ⟨lo,hi⟩ := mem_Ico.mp mem
    have residue := zamia_residue bad
    change (e-E)/6 ∈ zamiaIndices _ _ _
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),d,?_⟩
    rwa [show E+(7-E%6)%6+6*((e-E)/6)=e by omega]
  intro e he f hf eq
  obtain ⟨mem,d,bad⟩ := mem_filter.mp he
  obtain ⟨mem',x,bad'⟩ := mem_filter.mp hf
  have lo := (mem_Ico.mp mem).1
  have lo' := (mem_Ico.mp mem').1
  have re := zamia_residue bad
  have rf := zamia_residue bad'
  change (e-E)/6=(f-E)/6 at eq
  omega

theorem zamia_six_step (E : ℕ) (high : 80 ≤ Nat.log 2 N) :
    Nat.log 2 N*(zamiaIndices E 6 N).card ≤ 56*N := by
  have sigma : aniseSigma 36=91/36 := by
    unfold aniseSigma
    rw [show Nat.divisors 36={1,2,3,4,6,9,12,18,36} by decide]
    norm_num
  have h := zamia_large (by decide : 0<6) E high
  rw [show 6*6=36 by decide,sigma] at h
  have le : (Nat.log 2 N:ℚ)*(zamiaIndices E 6 N).card ≤ 56*N :=
    h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N))
  exact_mod_cast le

#print axioms zamia_residue
#print axioms zamia_restrict
#print axioms zamia_six_step

end FiveSeedForest
