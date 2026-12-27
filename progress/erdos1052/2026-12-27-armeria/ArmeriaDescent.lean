import ArmeriaStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t : ℕ} {S : Finset ℕ}

-- Keep distinct charged vertices. The ceiling 3q≤2^t+1 ensures that a
-- parent is not already present among the lower-index transitions.
theorem arm_descent (D : Data n S) (seed : AphSeed n S t) (tp : t.Prime)
    (big : 13≤t) (res : t%6=1) :
    ∃ p : ℕ,p≤t ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ AphSeed n S p ∧ ¬Nat.Prime ((2^p+1)/3) ∧
      ∃ Y : Finset ℕ,Y⊆anchorForest n S ∧ (∀ q∈Y,0<oddCost S {q}) ∧
        (∀ q∈Y,3*q≤2^t+1) ∧ t≤p^(2^(∑ q∈Y,(ordinaryChildren (anchorForest n S) q).card)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases prime : Nat.Prime ((2^t+1)/3)
    · let q := (2^t+1)/3
      have ot : Odd t := Nat.odd_iff.mpr (by omega)
      have hit : 3∣2^t+1 := by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow 2 1
      have eq : 2^t+1=3*q := (Nat.mul_div_cancel' hit).symm
      obtain ⟨qm,paid,a,lt,ap,ab,ar,child,grow⟩ := arm_step D seed big res prime eq
      obtain ⟨p,le,pp,pb,pr,ps,comp,Y,inc,cost,small,size⟩ := ih a lt child ap ab ar
      have sep : 2^a+1<3*q := by
        have := Nat.pow_lt_pow_right (by decide : 1<2) lt
        omega
      have fresh : q∉Y := fun m => (not_lt_of_ge (small q m)) sep
      refine ⟨p,le.trans lt.le,pp,pb,pr,ps,comp,insert q Y,insert_subset qm inc,?_,?_,?_⟩
      · intro r rm
        rcases mem_insert.mp rm with rfl|m
        · exact paid
        exact cost r m
      · intro r rm
        rw [eq]
        rcases mem_insert.mp rm with rfl|m
        · exact le_rfl
        exact (small r m).trans sep.le
      rw [sum_insert fresh]
      exact grow p _ pb size
    refine ⟨t,le_rfl,tp,big,res,seed,prime,∅,empty_subset _,?_,?_,?_⟩ <;> simp

#print axioms arm_descent

end FiveSeedForest
