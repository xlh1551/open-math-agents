import Woodruff53Payment

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {t r Q : ℕ} {F : Finset ℕ}

theorem wdr_prod (same : ∀ p ∈ F, p ≡ 1 [MOD t]) :
    (∏ p ∈ F, p) ≡ 1 [MOD t] := by
  induction F using Finset.induction_on with
  | empty => rw [prod_empty]
  | @insert p F miss ih =>
    rw [prod_insert miss]
    have lower := ih fun q qm => same q (mem_insert_of_mem qm)
    simpa only [one_mul] using (same p (mem_insert_self _ _)).mul lower

/-- Two distinct exceptional roots would consume both labels.
All remaining roots would be one modulo eight, giving the wrong
residue for their squarefree product. -/
theorem wdr_unique (sq : Squarefree Q) (res : Q % 8 = 3)
    (root : ∀ p ∈ Q.primeFactors, p % 8 = 1 ∨ p % 8 = 3)
    (pay : ∀ p ∈ Q.primeFactors, p % 8 = 3 → 17 ∣ p+1 ∨ 53 ∣ p+1)
    (once : ∀ p ∈ Q.primeFactors, ∀ q ∈ Q.primeFactors, p ≠ q →
      (17 ∣ p+1 → ¬17 ∣ q+1) ∧ (53 ∣ p+1 → ¬53 ∣ q+1))
    (rm : r ∈ Q.primeFactors) (sr : r % 8 = 3) :
    ∀ u ∈ Q.primeFactors, u ≠ r → u % 8 = 1 := by
  intro u um ne
  by_contra miss
  have su := (root u um).resolve_left miss
  have first := pay r rm sr
  have second := pay u um su
  have pair := once u um r rm ne
  have outside : ∀ p ∈ (Q.primeFactors.erase r).erase u, p ≡ 1 [MOD 8] := by
    intro p pm
    obtain ⟨pu, left⟩ := mem_erase.mp pm
    obtain ⟨pr, hp⟩ := mem_erase.mp left
    change p % 8 = 1 % 8
    apply (root p hp).resolve_right
    intro third
    have paid := pay p hp third
    have a := once p hp u um pu
    have b := once p hp r rm pr
    tauto
  have h := ((wdr_prod outside).mul_left u).mul_left r
  have keep : u ∈ Q.primeFactors.erase r := mem_erase.mpr ⟨ne, um⟩
  rw [mul_prod_erase _ (fun p : ℕ => p) keep, mul_prod_erase _ (fun p : ℕ => p) rm,
    Nat.prod_primeFactors_of_squarefree sq, mul_one] at h
  change Q % 8 = (r*u) % 8 at h
  rw [res, Nat.mul_mod, sr, su] at h
  exact (by decide : ¬(3 = (3*3)%8)) h

#print axioms wdr_prod
#print axioms wdr_unique

end FiveSeedForest
