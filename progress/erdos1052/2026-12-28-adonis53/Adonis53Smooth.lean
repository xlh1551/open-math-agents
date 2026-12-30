import Acer53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- The five repeated primes and the 56 possible small ordinary primes. -/
def adoSupport : List ℕ := [
  11,17,19,53,79,151,241,373,577,631,967,1153,1291,1801,1933,2887,3001,
  3343,4027,4597,4663,4831,5167,5323,5737,7207,8053,9157,9661,10111,
  10267,10333,11551,12007,13567,13903,14173,14407,16111,16411,16747,
  18313,20533,21487,22153,23857,23977,24007,24547,27763,28813,32911,
  33493,36541,47713,47743,49057,49927,53503,56473,57037]

theorem ado_sorted : adoSupport.Pairwise (· ≤ ·) := by decide +kernel

theorem ado_listed :
    (∀ q ∈ crlLabels 53, q ∈ adoSupport ∧ oxsRepeat q = true) ∧
    (∀ q ∈ trfBase, q ∈ adoSupport) ∧ (∀ z ∈ zzpRows, z.1 ∈ adoSupport) := by
  decide +kernel

/-- For a halved shift congruent to one modulo 1536, an explicit
proper divisor certifies that its proposed root is composite. -/
def adoSieve (b : ℕ) : Bool :=
  decide (b%1536 ≠ 1) || ([7,499,641,1709,151,5] : List ℕ).any fun d =>
    decide (1 < d ∧ d < 2*b-1 ∧ d ∣ 2*b-1)

theorem ado_sieve : oxsGen adoSieve (2^23) (2^26) 27 1 adoSupport = true := by
  decide +kernel

theorem ado_smooth {p b : ℕ} (pr : p.Prime) (lo : 2^24 < p)
    (eq : p+1 = 2*b) (res : b%1536 = 1) (cover : oxsCover b adoSupport) :
    2^27 < p := by
  by_contra! small
  have check := oxs_gen (f := 27) (x := 1) (lo := 2^23) (top := 2^26) ado_sorted cover (by omega) (by omega)
    (by omega) (by omega) ado_sieve
  rw [one_mul, adoSieve, decide_eq_false (not_not.mpr res), Bool.false_or] at check
  obtain ⟨d, _, hit⟩ := List.any_eq_true.mp check
  obtain ⟨gt, lt, dv⟩ := of_decide_eq_true hit
  rw [show 2*b-1 = p by omega] at lt dv
  have := pr.eq_one_or_self_of_dvd d dv
  omega

#print axioms ado_sorted
#print axioms ado_listed
#print axioms ado_sieve
#print axioms ado_smooth

end FiveSeedForest
