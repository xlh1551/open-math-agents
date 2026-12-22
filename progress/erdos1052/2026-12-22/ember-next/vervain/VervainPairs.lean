import VervainUnique

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def vervainPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (range (N+1) ×ˢ range (2^N+2)).filter fun x => VervainBad x.1 x.2

noncomputable def vervainExponents (N : ℕ) := (vervainPairs N).image Prod.fst

theorem vervain_mem : (e,d)∈vervainPairs N ↔ e≤N ∧ VervainBad e d := by
  simp only [vervainPairs,mem_filter,mem_product,mem_range]
  constructor
  · exact fun ⟨⟨le,_⟩,w⟩ => ⟨by omega,w⟩
  rintro ⟨le,bad⟩
  have := Nat.le_of_dvd (Nat.succ_pos _) bad.2.1
  have := Nat.pow_le_pow_right (by decide : 0<2) le
  exact ⟨⟨by omega,by omega⟩,bad⟩

theorem vervain_projection (N : ℕ) : (vervainExponents N).card=(vervainPairs N).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨e,d⟩ he ⟨e',f⟩ hf eq
  change e=e' at eq
  subst e'
  obtain ⟨one,dp,_⟩ := vervain_prime (vervain_mem.mp he).2
  obtain ⟨two,fp,_⟩ := vervain_prime (vervain_mem.mp hf).2
  exact Prod.ext rfl (vervain_unique one two dp fp)

theorem vervain_member (mem : e∈vervainExponents N) :
    e≤N ∧ 1<e ∧ ∃ d, VervainBad e d := by
  obtain ⟨⟨f,d⟩,m,rfl⟩ := mem_image.mp mem
  obtain ⟨le,bad⟩ := vervain_mem.mp m
  exact ⟨le,(vervain_prime bad).2.2,d,bad⟩

theorem vervain_support (N : ℕ) : vervainExponents N ⊆ Icc 1 N := by
  intro e mem
  obtain ⟨le,gt,_⟩ := vervain_member mem
  exact mem_Icc.mpr ⟨gt.le,le⟩

#print axioms vervain_mem
#print axioms vervain_projection
#print axioms vervain_member
#print axioms vervain_support

end FiveSeedForest
