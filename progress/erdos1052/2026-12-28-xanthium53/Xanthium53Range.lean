import Xanthium53Bound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {s a b m k n start : ℕ} {S W : Finset ℕ} {pool : List ℕ}

def xntHi (s a b k : ℕ) : ℕ := k*a*s / (a*s-(s+1)*b) + 1

theorem xnt_upper (sp : 0 < s) (bp : 0 < b)
    (gap : (s+1)*b < a*s) (mp : 1 ≤ m)
    (rhs : ((a:ℚ)/b - (s+1:ℚ)/s) * (m-1) ≤ k * ((a:ℚ)/b)) :
    m ≤ xntHi s a b k := by
  have bound : (m-1) * (a*s-(s+1)*b) ≤ k*a*s := by
    have scaled : ((m:ℚ)-1) * ((a:ℚ)*s - (s+1:ℚ)*b) ≤ (k:ℚ)*a*s := by
      field_simp at rhs
      linarith only [rhs]
    have h : ((↑(m-1:ℕ)):ℚ) * ↑(a*s-(s+1)*b:ℕ) ≤ (k:ℚ)*a*s := by
      rw [Nat.cast_sub mp, Nat.cast_sub gap.le]
      push_cast
      exact scaled
    exact_mod_cast h
  have h := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt gap)).mpr bound
  unfold xntHi
  omega

theorem xnt_range (D : Data n S) (ready : vltReady n S W pool.toFinset)
    (mm : m ∈ W) (least : ∀ q ∈ W, m ≤ q) (floor : start ≤ m)
    (cap : W.card ≤ k) (bp : 0 < b) (gap : (wcrScale+1)*b < a*wcrScale)
    (low : 1/vsaDelta ≤ (a:ℚ)/b * arnRatio W)
    (high : (a:ℚ)/b * arnRatio W ≤ vsaDelta) :
    max start (wcrLo wcrScale a b) ≤ m ∧ m ≤ xntHi wcrScale a b k := by
  have big := (ced_spec D (ready.1 mm)).1.one_lt
  have hi := xnt_bound big least cap (by positivity) high
  rw [wcr_scale.2] at hi
  exact ⟨(wcr_range D ready mm least floor bp gap low high).1,
    xnt_upper wcr_scale.1 bp gap big.le hi⟩

#print axioms xnt_upper
#print axioms xnt_range

end FiveSeedForest
