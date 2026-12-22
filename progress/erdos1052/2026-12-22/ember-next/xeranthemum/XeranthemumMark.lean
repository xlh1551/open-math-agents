import XeranthemumPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def XerMarked (L H : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a v : ℕ, a+v≤L → (∀ i∈S, i<a ∨ a+v ≤ i) → XerLimits L H a v

def XerGaps (m n A B : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a b : ℕ, m≤a → a≤b → b≤n → (∀ i∈S, i<a ∨ b ≤ i) →
    b-a<a-m+A ∧ b-a<n-b+B

variable {S : Finset ℕ}

theorem xer_gaps (marks : XerMarked L H S) : XerGaps 0 L (2*H) H S := by
  intro a b _ le stop skip
  have lim := marks a (b-a) (by omega) (by rwa [Nat.add_sub_of_le le])
  unfold XerLimits at lim
  omega

theorem xer_left (marks : XerGaps m n H H S) (room : m+H≤n) :
    ∃i∈S, XerGaps (m+H) n (2*H) H (S.erase i) := by
  have mem : ∃i∈S, m ≤ i ∧ i<m+H := by
    by_contra! no
    have := (marks m (m+H) le_rfl (by omega) room (by
      intro i hi
      have := no i hi
      omega)).1
    omega
  obtain ⟨i,hi,_,lt⟩ := mem
  refine ⟨i,hi,?_⟩
  intro a b ma ab bn skip
  have := marks a b (by omega) ab bn (by
    intro k hk
    by_cases same : k=i
    · omega
    exact skip k (mem_erase.mpr ⟨same,hk⟩))
  omega

theorem xer_right (marks : XerGaps m n (2*H) H S) (room : m+H≤n) :
    ∃i∈S, XerGaps m (n-H) (2*H) (2*H) (S.erase i) := by
  have mem : ∃i∈S, n-H ≤ i ∧ i<n := by
    by_contra! no
    have := (marks (n-H) n (by omega) (by omega) le_rfl (by
      intro i hi
      have := no i hi
      omega)).2
    omega
  obtain ⟨i,hi,le,_⟩ := mem
  refine ⟨i,hi,?_⟩
  intro a b ma ab bn skip
  have := marks a b ma ab (by omega) (by
    intro k hk
    by_cases same : k=i
    · omega
    exact skip k (mem_erase.mpr ⟨same,hk⟩))
  omega

#print axioms xer_gaps
#print axioms xer_left
#print axioms xer_right

end FiveSeedForest
