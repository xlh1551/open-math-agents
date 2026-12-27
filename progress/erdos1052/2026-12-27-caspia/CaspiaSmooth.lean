import CaspiaFactors

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def cspLabels (t : ℕ) : List ℕ := [11, 17, 19, t, 79]

-- At each support prime retain just the powers below the common cap.
def cspSmooth (H y : ℕ) : List ℕ → List ℕ
  | [] => [y]
  | p::ps => (cspSmooth H y ps).flatMap (cspPowers p H 51)

-- A candidate is a shift y=q+1. The dyadic charge i is fixed for this list.
def cspOptions (t : ℕ) (xs : List ℕ) (L H i : ℕ) : List ℕ :=
  ((avnProducts xs (H / 2^i)).flatMap fun z =>
    cspSmooth H (2^i*z) (cspLabels t)).filter fun y =>
      let q := y-1
      decide (L < y) && decide (q%6 = 1) && decide (q ≠ 19) && decide (q ≠ 79) &&
        cspSieve q

abbrev CspNext := List ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def cspStep (t : ℕ) (xs : List ℕ) (r A B d : ℕ) (next : CspNext) : Bool :=
  if B ≤ A ∨ d < 10 then true else
    let Q := 2^50+1
    let g := (B-A)*Q-19*B
    if g = 0 then false else
      let L := max (r+1) ((B-1)/(B-A))
      let H := min (2^50) ((d-10)*B*Q/g)
      if H ≤ L then true else
        (List.range (d-10)).all fun k =>
          (cspOptions t xs L H (k+1)).all fun y =>
            let q := y-1
            next (q::xs) q (A*y) (B*q) (d-(k+1))

def cspTree (t : ℕ) : ℕ → CspNext
  | 0 => fun _ _ _ _ _ => false
  | f+1 => fun xs r A B d => cspStep t xs r A B d (cspTree t f)

-- No positive result can be obtained by stopping inside the tail window.
theorem csp_near {t r A B d : ℕ} {xs : List ℕ} (next : CspNext)
    (ab : A < B) (ten : 10 ≤ d) (near : (B-A)*(2^50+1) ≤ 19*B) :
    cspStep t xs r A B d next = false := by
  have ok : ¬(B ≤ A ∨ d < 10) := by omega
  simp only [cspStep, if_neg ok, Nat.sub_eq_zero_of_le near, if_true]

#print axioms csp_near

end FiveSeedForest
