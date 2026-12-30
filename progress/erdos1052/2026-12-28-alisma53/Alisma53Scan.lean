import Alder53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- A packed row stores the least entry in its low 45 bits. The
membership check can only step past entries strictly smaller than z. -/
def aliFind (z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, b => !(b == 0) &&
      (let v := b % 35184372088832
       (v == z) || (v.blt z && aliFind z f (b / 35184372088832)))

def aliQuarter (T : ℕ → ℕ) (bot stop z : ℕ) : Bool :=
  (z%1536).blt bot || !(Nat.blt (z%1536) stop) || aliFind z 56 (T (z%1536))

/-- The certification only requires coverage. Any extra values in a
row will go through the same child tests as the required entries. -/
def aliCertified (B : List ℕ) (T : ℕ → ℕ) (t : ℕ) : Prop :=
  (∀ q ∈ B, q.Prime ∧ q ∉ crlLabels 53) ∧
  ∀ z : ℕ, 0 < z → z ≤ 2^t → oxsCover z (oxsPrimes B) →
    aliFind z 56 (T (z%1536)) = true

variable {B : List ℕ} {T : ℕ → ℕ} {t z bot stop f b m lo top : ℕ}

theorem ali_quarter (ok :
    oxsGen (aliQuarter T bot stop) 0 (2^t) (t+1) 1 (oxsPrimes B) = true)
    (pos : 0 < z) (cap : z ≤ 2^t) (cover : oxsCover z (oxsPrimes B))
    (low : bot ≤ z%1536) (high : z%1536 < stop) :
    aliFind z 56 (T (z%1536)) = true := by
  have fuel : z < 2^(t+1) := by rw [pow_succ]; omega
  have hit := oxs_gen (oxs_sorted B) cover pos fuel (by simpa only [one_mul] using pos)
    (by simpa only [one_mul] using cap) ok
  have upper : (z%1536).blt stop = true := by rw [Nat.blt_eq]; exact high
  rwa [one_mul, aliQuarter, ger_blt low, upper, Bool.not_true, Bool.false_or,
    Bool.false_or] at hit

theorem ali_certified (base : ∀ q ∈ B, q.Prime ∧ q ∉ crlLabels 53)
    (q0 : oxsGen (aliQuarter T 0 384) 0 (2^t) (t+1) 1 (oxsPrimes B) = true)
    (q1 : oxsGen (aliQuarter T 384 768) 0 (2^t) (t+1) 1 (oxsPrimes B) = true)
    (q2 : oxsGen (aliQuarter T 768 1152) 0 (2^t) (t+1) 1 (oxsPrimes B) = true)
    (q3 : oxsGen (aliQuarter T 1152 1536) 0 (2^t) (t+1) 1 (oxsPrimes B) = true) :
    aliCertified B T t := by
  refine ⟨base, ?_⟩
  intro z pos cap cover
  by_cases a : z%1536 < 384
  · exact ali_quarter q0 pos cap cover (Nat.zero_le _) a
  by_cases c : z%1536 < 768
  · exact ali_quarter q1 pos cap cover (by omega) c
  by_cases d : z%1536 < 1152
  · exact ali_quarter q2 pos cap cover (by omega) d
  exact ali_quarter q3 pos cap cover (by omega) (by omega)

/-- Multiply each digit by m, stopping as soon as the shift exceeds
top. Only the first f digits can be used by the membership certificate. -/
def aliScan (test valid : ℕ → Bool) (m lo top : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, b => (b == 0) ||
      (let v := b % 35184372088832
       let u := m*v
       top.blt u || ((!lo.blt u || !valid v || test u) &&
         aliScan test valid m lo top f (b / 35184372088832)))

/-- The same packed row and fuel occur in both checks. Earlier digits
are below z, so a successful search cannot terminate early above top. -/
theorem ali_scan {test valid : ℕ → Bool} (found : aliFind z f b = true)
    (low : lo < m*z) (high : m*z ≤ top) (use : valid z = true)
    (ok : aliScan test valid m lo top f b = true) : test (m*z) = true := by
  induction f generalizing b with
  | zero => exact (Bool.false_ne_true found).elim
  | succ f ih =>
    simp only [aliFind, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, Nat.blt_eq] at found
    have nz : (b == 0) = false := by
      have h := found.1
      cases e : (b == 0) with
      | false => rfl
      | true => rw [e] at h; contradiction
    have small : b%35184372088832 ≤ z :=
      found.2.elim Eq.le (fun h => h.1.le)
    have cap := (Nat.mul_le_mul_left m small).trans high
    simp only [aliScan, nz, Bool.false_or, ger_blt cap, Bool.and_eq_true] at ok
    rcases found.2 with same | more
    · have lower : lo.blt (m*z) = true := by rw [Nat.blt_eq]; exact low
      simpa only [same, lower, use, Bool.not_true, Bool.false_or] using ok.1
    exact ih more.2 ok.2

#print axioms ali_quarter
#print axioms ali_certified
#print axioms ali_scan

end FiveSeedForest
