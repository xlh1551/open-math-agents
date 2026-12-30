import Alisma53Scan
import Alisma53Free

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- Both classes are tested when applicable. The second scan can be
omitted only if the first was required and the two row indices agree.
An inverse failure leaves the computation unresolved. -/
def aliPair (T : ℕ → ℕ) (test valid : ℕ → Bool)
    (lo top j h k i x y v : ℕ) : Bool :=
  let scan := fun r => aliScan test valid (2^i*v) lo top 56 (T r)
  let a := aldInv v
  let c := aldCoeff j h i x y*v
  let d := aldInv c
  let r := d*aldRight j h i x%1536
  ((i != 1) || (a*v%1536 == 1 && scan (a%1536))) &&
    ((h != k+1) || (d*c%1536 == 1 && ((i == 1 && r == a%1536) || scan r)))

variable {B J : List ℕ} {T : ℕ → ℕ} {test valid : ℕ → Bool}
  {lo top j h k i x y v z w t : ℕ}

theorem ali_pair (split : w = v*z)
    (classes : (i = 1 ∧ w%1536 = 1) ∨
      (h = k+1 ∧ Nat.ModEq 1536 (aldCoeff j h i x y*w) (aldRight j h i x)))
    (ok : aliPair T test valid lo top j h k i x y v = true) :
    aliScan test valid (2^i*v) lo top 56 (T (z%1536)) = true := by
  simp only [aliPair, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  have first := fun (one : i = 1) =>
    ok.1.resolve_left (by rw [one,bne_self_eq_false]; decide)
  rcases classes with ⟨one, hit⟩ | ⟨eq, hit⟩
  · obtain ⟨inv, scan⟩ := first one
    have unit : Nat.ModEq 1536 (1*w) 1 := by rw [one_mul]; exact hit
    have row := ald_bucket split unit (by simpa only [one_mul] using inv)
    rw [mul_one, one_mul] at row
    rwa [row]
  obtain ⟨inv, scan⟩ := ok.2.resolve_left (by rw [eq,bne_self_eq_false]; decide)
  rw [ald_bucket split hit inv]
  rcases scan with ⟨one, same⟩ | found
  · rw [same]
    exact (first one).2
  exact found

/-- The outer generator runs only on factors outside the fixed
support. The odd part of the shift is the product of its output and
the digit found in the residue table. -/
def aliLookup (B : List ℕ) (T : ℕ → ℕ) (test : ℕ → Bool) (J : List ℕ)
    (lo top j h k i x y : ℕ) : Bool :=
  let limit := top/2^i
  oxsGen (aliPair T test (aliFree J B) lo top j h k i x y) 0 limit
    (Nat.log2 limit+1) 1 (aldOuter J B)

theorem ali_lookup (cert : aliCertified B T t) (cap : top/2^i ≤ 2^t)
    (low : lo < 2^i*w) (high : 2^i*w ≤ top) (cover : oxsCover w (oxsPrimes J))
    (classes : (i = 1 ∧ w%1536 = 1) ∨
      (h = k+1 ∧ Nat.ModEq 1536 (aldCoeff j h i x y*w) (aldRight j h i x)))
    (ok : aliLookup B T test J lo top j h k i x y = true) :
    test (2^i*w) = true := by
  have wp : 0 < w := Nat.pos_of_ne_zero fun zero => by rw [zero, mul_zero] at low; omega
  obtain ⟨v,z,split,vp,zp,outer,inner,free⟩ := ald_split wp cover cert.1
  have small : w ≤ top/2^i :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rwa [mul_comm])
  have vl : v ≤ top/2^i := (Nat.le_mul_of_pos_right v zp).trans (split ▸ small)
  have zl : z ≤ 2^t := (Nat.le_mul_of_pos_left z vp).trans (split ▸ small.trans cap)
  have fuel : v < 2^(Nat.log2 (top/2^i)+1) := by
    have nz := (vp.trans_le vl).ne'
    exact vl.trans_lt (lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 nz).mpr le))
  unfold aliLookup at ok
  have hit := oxs_gen (ald_sorted J B) outer vp fuel (by simpa only [one_mul] using vp)
    (by simpa only [one_mul] using vl) ok
  rw [one_mul] at hit
  have scan := ali_pair split classes hit
  rw [split, ←mul_assoc] at low high ⊢
  exact ali_scan (cert.2 z zp zl inner) low high (ali_free cert.1 free) scan

#print axioms ali_pair
#print axioms ali_lookup

end FiveSeedForest
