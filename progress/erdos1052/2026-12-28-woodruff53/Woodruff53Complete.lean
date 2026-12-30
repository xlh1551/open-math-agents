import Woodruff53Other

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- The original quotient is composite. Exactly one root is
three modulo eight. Its shift consumes a spare label, and another
root is one modulo 24 but differs from one modulo that label. -/
theorem wdr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    let e := padicValNat 2 n
    let Q := arnU e
    ¬Q.Prime ∧ ∃ r u z : ℕ,
      r ∈ Q.primeFactors ∧ u ∈ Q.primeFactors ∧ u ≠ r ∧
      r % 8 = 3 ∧ (z = 17 ∨ (z = 53 ∧ 13567 ∉ lotChosen n S)) ∧
      z ∣ r+1 ∧ ¬z^2 ∣ r+1 ∧ ¬(u ≡ 1 [MOD z]) ∧
      (∀ p ∈ Q.primeFactors, e ∣ p-1 ∧ 2*e < p ∧ (p ≠ r → p % 24 = 1)) := by
  intro e Q
  have seed := arn_start D
  have eq : 2^e+1 = 3*Q := arn_identity seed.odd
  have sq : Squarefree Q := (arn_squarefree D seed).1
  have eight : 8 ∣ 2^e := pow_dvd_pow 2 (show 3 ≤ e from (by decide : 3 ≤ 17).trans large)
  have res : Q % 8 = 3 := by omega
  obtain ⟨r, pr, rd, sr, z, zm, _, dv⟩ := aph_paid D seed.base
    ((by decide : 13 ≤ 17).trans large) seed.odd eq
  have rm : r ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨pr, rd, by omega⟩
  obtain ⟨label, single, _⟩ := wdr_charge D large cost at60 rm zm dv
  have either : z = 17 ∨ z = 53 := label.imp_right And.left
  obtain ⟨u, um, ne, away⟩ := wdr_other sq seed.odd eq rm either dv
  have comp : ¬Q.Prime := by
    intro qp
    obtain ⟨pu, ud, _⟩ := Nat.mem_primeFactors.mp um
    exact ne (((Nat.prime_dvd_prime_iff_eq pu qp).mp ud).trans
      ((Nat.prime_dvd_prime_iff_eq pr qp).mp rd).symm)
  refine ⟨comp, r, u, z, rm, um, ne, sr, label, dv, single, away, ?_⟩
  have shape := (scl_equality D large cost).1
  have once (p : ℕ) (pm : p ∈ Q.primeFactors) (v : ℕ) (vm : v ∈ Q.primeFactors)
      (different : p ≠ v) :
      (17 ∣ p+1 → ¬17 ∣ v+1) ∧ (53 ∣ p+1 → ¬53 ∣ v+1) := by
    have inside := (wdr_root D large cost at60 vm).2.1
    constructor
    · intro hp hv
      exact different ((wdr_charge D large cost at60 pm
        (show 17 ∈ S by rw [shape]; decide) hp).2.2 v inside hv).symm
    intro hp hv
    exact different ((wdr_charge D large cost at60 pm
      (show 53 ∈ S by rw [shape]; decide) hp).2.2 v inside hv).symm
  have uniq := wdr_unique sq res
    (fun _ pm => (wdr_root D large cost at60 pm).2.2.2.1)
    (fun _ pm s => wdr_paid D large cost at60 pm s) once rm sr
  intro p pm
  obtain ⟨_, _, six, _, div, lt⟩ := wdr_root D large cost at60 pm
  refine ⟨div, lt, ?_⟩
  intro miss
  have one := uniq p pm miss
  omega

#print axioms wdr_complete

end FiveSeedForest
