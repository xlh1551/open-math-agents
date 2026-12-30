import Yellowwood53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n d p q : ℕ} {S : Finset ℕ}

/-- The support, two and every possible ordinary outside prime
below 3000 divide this number. -/
def ywxA : ℕ := 2*11*17*19*53*79*151*241*373*577*631*967*1153*1291*1801*1933*2887

def ywxSmall (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ insert 2 S, p ∣ ywxA) ∧
  (∀ p ∈ crdOutside n S \ S, p < 3000 → p ∣ ywxA)

theorem ywx_small (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ywxSmall n S := by
  constructor
  · rw [(scl_equality D large cost).1]
    decide +kernel
  intro p pm lt
  have member : p ∈ kdnOutside n S false :=
    mem_sdiff.mpr ⟨pm, by change p ∉ (∅ : Finset ℕ); simp⟩
  by_cases hit : p ∈ trfBase
  · exact (show ∀ r ∈ trfBase, r ∣ ywxA by decide +kernel) p hit
  have extra := (trf_complete D large cost at60).2
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨member, hit⟩, by omega⟩)
  exact (show ∀ r ∈ trfNext, r < 3000 → r ∣ ywxA by decide +kernel) p extra lt

/-- Every prime divisor of a part of q+1 coprime to ywxA must
itself be an ordinary outside vertex, hence at least 3000. -/
theorem ywx_factor (D : Data n S) (small : ywxSmall n S)
    (qm : q ∈ crdOutside n S \ S) (cop : Nat.Coprime d ywxA)
    (hit : d ∣ q+1) (pr : p.Prime) (pd : p ∣ d) :
    p ∈ crdOutside n S \ S ∧ 3000 ≤ p := by
  have no : ¬p ∣ ywxA := fun h => pr.not_dvd_one (cop ▸ Nat.dvd_gcd pd h)
  have miss : p ∉ insert 2 S := fun m => no (small.1 p m)
  obtain ⟨ne, out⟩ := not_or.mp (fun h => miss (mem_insert.mpr h))
  obtain ⟨qo, qo'⟩ := mem_sdiff.mp qm
  have eq := (crl_plain D qo qo').1
  have m : p ∈ crdOutside n S \ S :=
    mem_sdiff.mpr ⟨ctn_force D pr ne qo (by rw [eq]; exact pd.trans hit), out⟩
  exact ⟨m, le_of_not_gt (fun h => no (small.2 p m h))⟩

/-- In the range of the sieve, a nontrivial divisor d of q+1
coprime to ywxA has no prime factor at or below its square root. -/
theorem ywx_jump (D : Data n S) (small : ywxSmall n S)
    (qm : q ∈ crdOutside n S \ S) (two : 2 ≤ d) (bound : d < 3000*3000)
    (cop : Nat.Coprime d ywxA) (hit : d ∣ q+1) :
    d ∈ crdOutside n S \ S ∧ 3000 ≤ d ∧ d%6 = 1 := by
  have prime : d.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨two, ?_⟩
    intro m low le dvd
    obtain ⟨p, pr, pd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have big := (ywx_factor D small qm cop hit pr (pd.trans dvd)).2
    have lt := lt_of_le_of_lt le (Nat.sqrt_lt.mpr bound)
    have hm := Nat.le_of_dvd (show 0 < m by omega) pd
    omega
  obtain ⟨dm, lower⟩ := ywx_factor D small qm cop hit prime (dvd_refl d)
  obtain ⟨m, out⟩ := mem_sdiff.mp dm
  exact ⟨dm, lower, (crl_plain D m out).2.2⟩

#print axioms ywx_small
#print axioms ywx_factor
#print axioms ywx_jump

end FiveSeedForest
