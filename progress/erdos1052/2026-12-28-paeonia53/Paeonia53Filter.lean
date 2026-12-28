import Oxalis53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n j u v p lo top c : ℕ} {S Y : Finset ℕ} {b : Bool} {J : List ℕ}
    {go : OrrSearch} {more : ℕ → Bool}

/-- At the current cutoff every prime is coprime to 100!. In the low
case both shifts allowed to use 11 are already below the cutoff. -/
def paeFilter (b : Bool) (x : ℕ) : Bool :=
  x%6 == 2 && (Bool.not b || x%11 != 0) && Nat.gcd (x-1) (Nat.factorial 100) == 1

theorem pae_filter (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2)
    (big : 373 < lo) (step : orrStep (kdnOutside n S b) Y J.toFinset S lo top c p) :
    paeFilter b (p+1) = true := by
  obtain ⟨pm,_,low,_,pr,res,_⟩ := step
  have mod6 : (p+1)%6 = 2 := by omega
  have eleven : (Bool.not b || (p+1)%11 != 0) = true := by
    cases b
    · rfl
    have miss : (p+1)%11 ≠ 0 := by
      intro zero
      have inside := mem_of_mem_erase (lvd_sub D true (mem_sdiff.mp pm).1)
      have old := lvd_hit D large (ha.mp rfl) inside (Nat.dvd_of_mod_eq_zero zero)
      omega
    simpa using miss
  have gcd : Nat.gcd p (Nat.factorial 100) = 1 := pr.coprime_factorial_of_lt (by omega)
  simp only [paeFilter, mod6, beq_self_eq_true, eleven, Nat.add_sub_cancel, gcd, Bool.true_and]

def paePass (more : ℕ → Bool) : Prop :=
  ∀ p : ℕ, 373 < p → p.Prime → more p = true

def paeVisit (b : Bool) (more : ℕ → Bool) (go : OrrSearch) (j u v : ℕ) (J : List ℕ) :
    OrrVisit :=
  oxsVisit (fun i x =>
    Bool.not (paeFilter b x) || Bool.not (more (x-1)) || orrChild go j u v J (x-1) i) J

theorem pae_visit (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (pass : paePass more) (big : 373 < lo)
    (step : orrStep (kdnOutside n S b) Y J.toFinset S lo top c p)
    (test : paeVisit b more go j u v J lo top c = true) :
    orrChild go j u v J p (branchCost p) = true := by
  have actual := oxs_complete D shape ha hb step test
  have accepted := pass p (big.trans_le step.2.2.1) step.2.2.2.2.1
  simpa only [pae_filter D large ha big step, Nat.add_sub_cancel, accepted, Bool.not_true,
    Bool.false_or] using actual

#print axioms pae_filter
#print axioms pae_visit

end FiveSeedForest
