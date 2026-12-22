import NarcissusFamily

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem narcissus_family (N B : ℕ) (odd : t%2=1) (small : t<16) :
    ∃ x : ℕ, B<x ∧ B<kerriaE x ∧ kerriaE x%16=t ∧ NarcissusGood N (kerriaE x) := by
  obtain ⟨r,_,eq⟩ := narcissus_choose odd small
  have large : 3≤N+B+3 := by omega
  obtain ⟨u,size,div,md⟩ := narcissus_offset large r
  obtain ⟨gt,good⟩ := narcissus_good large size div
  exact ⟨narcissusX u,by unfold narcissusX;omega,by omega,
    (narcissus_phase (by omega) md).trans eq,narcissus_mono good (by omega)⟩

theorem narcissus_unbounded (N B : ℕ) (odd : t%2=1) (small : t<16) :
    ∃ e : ℕ, B<e ∧ e%16=t ∧ KerriaGood N e := by
  obtain ⟨x,_,gt,z,good⟩ := narcissus_family N B odd small
  exact ⟨kerriaE x,gt,z,narcissus_kerria good⟩

theorem narcissus_infinite (N : ℕ) (odd : t%2=1) (small : t<16) :
    Set.Infinite {e : ℕ | e%16=t ∧ NarcissusGood N e} := by
  intro finite
  obtain ⟨B,cap⟩ := finite.bddAbove
  obtain ⟨x,_,gt,z,good⟩ := narcissus_family N B odd small
  exact (Nat.not_le.mpr gt) (cap (show kerriaE x∈{e : ℕ | e%16=t ∧ NarcissusGood N e}
    from ⟨z,good⟩))

#print axioms narcissus_family
#print axioms narcissus_unbounded
#print axioms narcissus_infinite

end FiveSeedForest
