import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.ModEq
namespace EvenFiveSource
/-- Binary powering with a bounded number of bits. All intermediate
products are reduced before the next squaring. -/
def twoResidue : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1%m
  | fuel+1, k, m =>
    if k=0 then 1%m else
    let t := twoResidue fuel (k/2) m
    let sq := t*t%m
    if k%2=0 then sq else 2*sq%m

theorem twoResidue_eq {fuel k m : ℕ} (bound : k<2^fuel) : twoResidue fuel k m=2^k%m := by
  induction fuel generalizing k with
  | zero =>
    have hk : k=0 := by simpa using bound
    subst k
    rfl
  | succ f ih =>
    by_cases z : k=0
    · subst k; simp [twoResidue]
    have b : k/2<2^f := by rw [pow_succ] at bound; omega
    simp only [twoResidue,if_neg z,ih b,Nat.mod_mul_mod,Nat.mul_mod_mod]
    split_ifs with ev
    · have eq : k=k/2+k/2 := by omega
      conv_rhs => lhs; rw [eq,pow_add]
    · have eq : k=(k/2+k/2)+1 := by omega
      conv_rhs => lhs; rw [eq,pow_succ,pow_add,Nat.mul_comm _ 2]

def sourcePrimes : List ℕ := [2,3,5,7,11,13,17,19,23,31,41,53,61,83,137,263,283,367,1021,1283,1621,1823,2203,2221,2741,2903,3121,3583,4703,5843,6163,6803,6863,7703,7963,8243]

structure SourceCheck where
  l : ℕ
  d : ℕ
  b : ℕ
  j : ℕ

def SourceCheck.valid (c : SourceCheck) (q : ℕ) : Bool := by
  -- The explicit computational decision procedure is used for the finite audit.
  exact if c.l=0 then decide (1<c.d ∧ c.d<q ∧ c.d∣q) else
    decide (c.d<65536 ∧ c.j<65536 ∧ c.l∈sourcePrimes ∧ c.d%2=1 ∧ c.l∣c.d ∧ q∣twoResidue 16 c.d q+1 ∧ ¬q∣twoResidue 16 (c.d/c.l) q+1 ∧
      (if c.b=0 then c.l%6≠1 else c.b∈sourcePrimes ∧ c.b∈({2,3,5,11,23,29,113}:Finset ℕ) ∧
        c.b∣c.j ∧ twoResidue 16 c.j c.l=1%c.l ∧ twoResidue 16 (c.j/c.b) c.l≠1%c.l))

end EvenFiveSource
