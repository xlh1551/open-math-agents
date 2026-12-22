import UmberGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umber_bad (m : e∈poppyExponents N 0 0) : e≤N ∧ ∃d, PoppyBad e d := by
  obtain ⟨⟨f,d⟩,mem,rfl⟩ := mem_image.mp m
  exact ⟨(poppy_mem.mp mem).1,d,(poppy_mem.mp mem).2.1⟩

theorem umber_support (N : ℕ) : poppyExponents N 0 0 ⊆ Icc 1 N := by
  intro e mem
  obtain ⟨le,d,h⟩ := umber_bad mem
  have := (quill_facts h).2.2.1
  exact mem_Icc.mpr ⟨by omega,le⟩

theorem umber_cut (big : 8≤b) (log : t=Nat.log 2 N) :
    poppyExponents N 0 0 ⊆ Icc 1 (128*(2^b)^4*t) ∪ umberCover N b := by
  intro e mem
  obtain ⟨le,d,h⟩ := umber_bad mem
  have large := (quill_facts h).2.2.1
  apply mem_union.mpr
  by_cases rough : UmberRough b e
  · exact Or.inr (umber_cover rough (by omega) le)
  have witness : ∃p : ℕ, p.Prime ∧ p∣e ∧ p≤2^b := by
    by_contra! no
    exact rough ⟨by omega,no⟩
  obtain ⟨p,hp,dv,small⟩ := witness
  have power : 256≤2^b := Nat.pow_le_pow_right (by decide : 0<2) big
  have lim := tansy_factor h hp.one_lt dv power small
  have step : Nat.log 2 e≤t := log.symm ▸ Nat.log_mono_right le
  exact Or.inl (mem_Icc.mpr ⟨by omega,lim.le.trans (Nat.mul_le_mul_left _ (by omega))⟩)

#print axioms umber_bad
#print axioms umber_support
#print axioms umber_cut

end FiveSeedForest
