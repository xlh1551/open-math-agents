import AlchemillaSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A J P X Y x : ℕ}

-- Integer version of summing the majorant A/(p*(p-1)).
theorem alc_tail (c : ℕ→ℕ) (bound : ∀ p∈Ioc x J, p^2*c p≤A) :
    x*(∑ p∈Ioc x J, c p)≤A := by
  by_cases le : x≤J
  · induction le using Nat.decreasingInduction with
    | self => simp
    | of_succ n hn ih =>
      have next := ih (fun p hp => bound p (by
        obtain ⟨low,hi⟩ := mem_Ioc.mp hp
        exact mem_Ioc.mpr ⟨by omega,hi⟩))
      have first := bound (n+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
      rw [←sum_Ioc_consecutive c (show n≤n+1 by omega) (by omega : n+1≤J),
        Nat.Ioc_succ_singleton,sum_singleton]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0<n+1)
      calc
        _ = (n+1)*n*c (n+1)+n*((n+1)*(∑ p∈Ioc (n+1) J,c p)) := by ring
        _ ≤ A+n*A := Nat.add_le_add
          ((Nat.mul_le_mul_right _ (show (n+1)*n≤(n+1)^2 by nlinarith)).trans first)
          (Nat.mul_le_mul_left _ next)
        _ = _ := by ring
  have empty : Ioc x J=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨a,b⟩ := mem_Ioc.mp hp
    omega
  simp [empty]

def alcMid (P x J : ℕ) : Finset ℕ :=
  (Ioc x J).filter fun p => p.Prime ∧ ¬p∣8*P

theorem alc_medium (P X Y x J : ℕ) :
    x*((alcMid P x J).biUnion (alcBad P X Y J)).card≤4*J^2 := by
  apply (Nat.mul_le_mul_left x card_biUnion_le).trans
  rw [alcMid,sum_filter]
  apply alc_tail
  intro p hp
  split
  · rename_i ok
    exact alc_small ok.1 ok.2 (mem_Ioc.mp hp).2
  simp

#print axioms alc_tail
#print axioms alc_medium

end FiveSeedForest
