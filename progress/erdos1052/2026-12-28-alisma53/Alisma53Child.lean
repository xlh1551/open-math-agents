import Alder53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- Reject a child whose candidate fails the base-two Fermat test before
entering the recursion. -/
def aliChild (go : AjuSearch) (j h k x y : ℕ) (J : List ℕ) (i t : ℕ) : Bool :=
  let p := t-1
  let next := ord53Next k p
  (p%6 != 1) || ajuCut (j-i) (h-1) next (x*p) (y*t) || (Nat.gcd p ajuDivisors.prod != 1) ||
    !(phxFermat p) || go t (j-i) (h-1) next (x*p) (y*t) (orrFree p J)

variable {n j h k x y p lo top : ℕ} {S Y : Finset ℕ} {J : List ℕ} {go : AjuSearch}

theorem ali_sieve (prime : p.Prime) (big : 16657 < p) :
    Nat.gcd p ajuDivisors.prod = 1 := by
  have all : ajuDivisors.all (fun d => decide (0 < d ∧ d ≤ 16657)) = true := by decide +kernel
  have product (T : List ℕ) (each : ∀ q ∈ T, p.Coprime q) : p.Coprime T.prod := by
    induction T with
    | nil => simp
    | cons q T ih =>
      rw [List.prod_cons, Nat.coprime_mul_iff_right]
      exact ⟨each q (by simp), ih fun a am => each a (by simp [am])⟩
  apply product
  intro d dm
  obtain ⟨pos, small⟩ := of_decide_eq_true (List.all_eq_true.mp all d dm)
  exact prime.coprime_iff_not_dvd.mpr fun dv => big.not_ge ((Nat.le_of_dvd pos dv).trans small)

theorem ali_child (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (step : orrStep (kdnOutside n S false) Y J.toFinset S lo top (j-h+1) p)
    (big : 16657 < p)
    (next : ord53State n S (insert p Y) (p+1) (j-branchCost p) (h-1)
      (ord53Next k p) (x*p) (y*(p+1)) (orrFree p J)) :
    aliChild go j h k x y J (branchCost p) (p+1) =
      go (p+1) (j-branchCost p) (h-1) (ord53Next k p) (x*p) (y*(p+1)) (orrFree p J) := by
  obtain ⟨_, _, _, _, prime, res, _⟩ := step
  have pass : phxFermat p = true := (phx_fermat p).trans (pnx_pass p (by omega) prime)
  simp only [aliChild, Nat.add_sub_cancel, res, bne_self_eq_false,
    aju_cut D large cost at60 next, ali_sieve prime big, pass, Bool.not_true, Bool.false_or]

#print axioms ali_sieve
#print axioms ali_child

end FiveSeedForest
