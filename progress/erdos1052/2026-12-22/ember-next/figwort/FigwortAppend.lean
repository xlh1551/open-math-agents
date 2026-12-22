import FigwortChain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W C Y : ℤ} {f : ℕ → ℤ}

def fgAppend (f : ℕ → ℤ) (a : ℕ) (Y : ℤ) (i : ℕ) : ℤ :=
  if i<a then f i else if i=a then Y else 0

theorem fg_append (h : ∀ i<a, |f i|≤W) (wp : 1≤W) (unit : |Y|≤W) (step : 0<v) :
    (∀ i<a+v, |fgAppend f a Y i|≤W) ∧
    (xerSupport (a+v) (fgAppend f a Y)).card≤(xerSupport a f).card+1 ∧
    xerPartial C (fgAppend f a Y) (a+v)=xerPartial C f a+2^a*Y := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    unfold fgAppend
    split
    · exact h i ‹i < a›
    split
    · exact unit
    rw [abs_zero]
    omega
  · have sub : xerSupport (a+v) (fgAppend f a Y) ⊆ insert a (xerSupport a f) := by
      intro i hi
      have ne := (mem_filter.mp hi).2
      by_cases eq : i=a
      · exact mem_insert.mpr (.inl eq)
      by_cases lo : i<a
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr lo,by simpa [fgAppend,lo] using ne⟩))
      simp [fgAppend,lo,eq] at ne
    exact (card_le_card sub).trans (card_insert_le _ _)
  unfold xerPartial
  rw [sum_range_add,←add_assoc]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i hi
    rw [fgAppend,if_pos (mem_range.mp hi)]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr step)]
  · simp [fgAppend]
  intro i _ ne
  simp [fgAppend,ne]

#print axioms fg_append

end FiveSeedForest
