import ChicoryComplete

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def chiStep (t : ℕ) (xs : List ℕ) (r A B d : ℕ) (next : CspNext) : Bool :=
  if B ≤ A ∨ d < 10 then true else
    let Q := 2^50+1
    let g := (B-A)*Q-26*B
    if g = 0 then false else
      let L := max (r+1) ((B-1)/(B-A))
      let H := min (2^50) ((d-10)*B*Q/g)
      if H ≤ L then true else
        (List.range (d-10)).all fun k =>
          (cspOptions t xs L H (k+1)).all fun y =>
            let q := y-1
            next (q::xs) q (A*y) (B*q) (d-(k+1))

def chiTree (t : ℕ) : ℕ → CspNext
  | 0 => fun _ _ _ _ _ => false
  | f+1 => fun xs r A B d => chiStep t xs r A B d (chiTree t f)

-- No positive result can be obtained by stopping inside the tail window.
theorem chi_near {t r A B d : ℕ} {xs : List ℕ} (next : CspNext)
    (ab : A < B) (ten : 10 ≤ d) (near : (B-A)*(2^50+1) ≤ 26*B) :
    chiStep t xs r A B d next = false := by
  have ok : ¬(B ≤ A ∨ d < 10) := by omega
  simp only [chiStep, if_neg ok, Nat.sub_eq_zero_of_le near, if_true]

#print axioms chi_near

end FiveSeedForest
