import FiveBothWeights
import FiveBothMassConsequence
import FiveBothCollisionExclusions
namespace FiveBothOrders
open FiveNoFive Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def loss (q : ℕ) := (if q=43 then 6 else 1) * (if q=692279617 then 4 else 1)
private theorem cubic_table :
    allowed.all (fun t => decide (t.2=3 ∨ t.2^2 ≤ loss t.2*(weight t.1)^3) ||
      FiveBothFurtherExclusions.excluded.contains t.1 || t.1==628579)=true := by decide +kernel

/-- Every divisor b of the exponent has a small-prime product bounded by
the square root of six times b cubed, after the factor three is removed. -/
theorem cubic_of_rows {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (ba : b∣padicValNat 2 n) (rows : HasRows b) :
    (∏q∈((2^b+1).primeFactors.filter (·≤1000000000)).erase 3,q)^2≤6*b^3 := by
  classical
  let F := ((2^b+1).primeFactors.filter (·≤1000000000)).erase 3
  have div (q : ℕ) (m : q∈F) : q∣2^b+1 := Nat.dvd_of_mem_primeFactors (mem_filter.mp (mem_erase.mp m).2).1
  have cover (q : ℕ) (m : q∈F) : ∃d,(d,q)∈allowed ∧ d∣b := by
    obtain ⟨pm,cap⟩ := mem_filter.mp (mem_erase.mp m).2
    exact rows (Nat.prime_of_mem_primeFactors pm) cap (div q m)
  let d (q : ℕ) := if h : q∈F then (cover q h).choose else 1
  have good (q : ℕ) (m : q∈F) : (d q,q)∈allowed ∧ d q∣b := by
    simpa [d,m] using (cover q m).choose_spec
  let w q := weight (d q)
  have joint : (∏q∈F,w q)∣b := by
    apply prod_dvd_of_isRelPrime
    · intro q qm r rm ne
      exact Nat.coprime_iff_isRelPrime.mp (all_weights.cop (d q,q) (good q qm).1 (d r,r) (good r rm).1 ne)
    · intro q qm
      exact (all_weights.bound (d q,q) (good q qm).1).1.trans (good q qm).2
  have pay (q : ℕ) (qm : q∈F) : q^2≤loss q*(w q)^3 := by
    obtain ⟨row,dv⟩ := good q qm
    have test := List.all_eq_true.mp cubic_table (d q,q) row
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at test
    rcases test with ((h|h)|bad)|same
    · exact False.elim ((mem_erase.mp qm).1 h)
    · exact h
    · exact False.elim (FiveBothFurtherExclusions.exclude bad D (dv.trans ba))
    · exact False.elim (FiveBothCollisions.bad628579 D (same ▸ dv.trans ba))
  have limit : (∏q∈F,loss q)≤6 := by
    unfold loss
    rw [prod_mul_distrib,prod_ite_eq' F 43 (fun _ => 6),prod_ite_eq' F 692279617 (fun _ => 4)]
    by_cases lo : 43∈F
    · have hi : 692279617∉F := fun m => FiveBothCollisions.cannot_pair D
          ((div _ lo).trans (binary_lift D ba)) ((div _ m).trans (binary_lift D ba))
      simp [lo,hi]
    · simp [lo]
      split <;> decide
  have pos : 0<b := by
    have res := D.residue
    exact Nat.pos_of_dvd_of_pos ba (by omega)
  calc (∏q∈F,q)^2 = ∏q∈F,q^2 := (prod_pow ..).symm
       _ ≤ ∏q∈F,(loss q*(w q)^3) := prod_le_prod' pay
       _ = (∏q∈F,loss q)*(∏q∈F,w q)^3 := by rw [prod_mul_distrib,prod_pow]
       _ ≤ _ := Nat.mul_le_mul limit (Nat.pow_le_pow_left (Nat.le_of_dvd pos joint) 3)
end FiveBothOrders
#print axioms FiveBothOrders.cubic_of_rows
