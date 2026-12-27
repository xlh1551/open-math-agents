import AntirrhinumCost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {s : ℕ} {A : Finset ℕ}

noncomputable def atrFamily (s : ℕ) :=
  (andmSet 1 (31*s)).powerset.filter fun A =>
    (∑ p∈A,(Nat.log 2 p+1)) ≤ 2*(64*(31*s))

noncomputable def atrMass (s : ℕ) : ℚ := ∑ A∈atrFamily s,∏ p∈A,atyRate p

theorem atr_pr (ha : A∈atrFamily s) {p : ℕ} (hp : p∈A) :
    p.Prime ∧ 8192≤p ∧ p≤2^(2*(31*s)) :=
  (andm_mem.mp (mem_powerset.mp (mem_filter.mp ha).1 hp)).1

theorem atr_size (ha : A∈atrFamily s) : (∏ p∈A,p) ≤ 2^(128*(31*s)) :=
  (andm_size A).trans (Nat.pow_le_pow_right (by decide) ((mem_filter.mp ha).2.trans (by omega)))

theorem atr_card (s : ℕ) : (atrFamily s).card ≤ 2^(128*(31*s)) := by
  have bd : (atrFamily s).card ≤ (Icc 1 (2^(128*(31*s)) : ℕ)).card := by
    apply card_le_card_of_injOn (fun A : Finset ℕ => ∏ p∈A,p)
    · intro A ha
      exact mem_Icc.mpr ⟨show 0<(∏ p∈A,p) from prod_pos fun _ hp => (atr_pr ha hp).1.pos,
        atr_size ha⟩
    intro A ha C hc eq
    change (∏ p∈A,p)=(∏ p∈C,p) at eq
    have same := congrArg Nat.primeFactors eq
    rwa [Nat.primeFactors_prod (fun _ hp => (atr_pr ha hp).1),
      Nat.primeFactors_prod (fun _ hp => (atr_pr hc hp).1)] at same
  simpa [Nat.card_Icc] using bd

theorem atr_one (s : ℕ) : 1≤atrMass s := by
  have empty : ∅∈atrFamily s := by simp [atrFamily]
  have nn (A : Finset ℕ) (ha : A∈atrFamily s) : 0≤∏ p∈A,atyRate p :=
    prod_nonneg fun _ hp => (aty_rate (atr_pr ha hp).2.1).1
  simpa only [atrMass,prod_empty] using single_le_sum nn empty

#print axioms atr_pr
#print axioms atr_size
#print axioms atr_card
#print axioms atr_one

end FiveSeedForest
