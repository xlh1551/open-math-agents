import XeranthemumPieces

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W C Z : ℤ} {c : ℕ → ℤ}

def xerSupport (L : ℕ) (c : ℕ → ℤ) : Finset ℕ :=
  (range L).filter (fun i => c i ≠ 0)

def xerPartial (C : ℤ) (c : ℕ → ℤ) (a : ℕ) : ℤ :=
  C+∑ i∈range a,(2:ℤ)^i*c i

theorem xer_tiny (start : |C|≤2^p) (coeff : ∀ i<L, |c i|≤2^p) (room : a≤L) :
    |xerPartial C c a|≤2^(a+p) := by
  induction a with
  | zero => simpa [xerPartial] using start
  | succ a ih =>
    have step : xerPartial C c (a+1)=xerPartial C c a+2^a*c a := by
      unfold xerPartial
      rw [sum_range_succ,add_assoc]
    have cap : |(2:ℤ)^a*c a|≤2^(a+p) := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^a),pow_add]
      exact mul_le_mul_of_nonneg_left (coeff a room) (by positivity)
    rw [step,show a+1+p=a+p+1 by omega,pow_succ]
    have := ih (by omega)
    exact (abs_add_le _ _).trans (by omega)

theorem xer_truncate (stop : a+v≤L)
    (skip : ∀ i∈xerSupport L c, i<a ∨ a+v ≤ i)
    (dvd : (2:ℤ)^L∣Z-xerPartial C c L) :
    (2:ℤ)^(a+v)∣Z-xerPartial C c a := by
  let m := L-a
  have id : L=a+m := by unfold m;omega
  have decomp : xerPartial C c L=xerPartial C c a+∑ i∈range m,(2:ℤ)^(a+i)*c (a+i) := by
    unfold xerPartial
    rw [id,sum_range_add,add_assoc]
  have dv := (pow_dvd_pow (2:ℤ) stop).trans dvd
  have tail : (2:ℤ)^(a+v)∣∑ i∈range m,(2:ℤ)^(a+i)*c (a+i) := by
    apply Finset.dvd_sum
    intro i hi
    have := mem_range.mp hi
    by_cases zero : c (a+i)=0
    · simp [zero]
    have mem : a+i∈xerSupport L c := mem_filter.mpr ⟨mem_range.mpr (by omega),zero⟩
    have := skip _ mem
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [decomp,←sub_sub] at dv
  simpa only [sub_add_cancel] using dvd_add dv tail

theorem xer_sparse (bad : PoppyBad e d) (room : XerRoom e d p) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |c i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C c L) :
    XerMarked L (xerSpan e d p) (xerSupport L c) := by
  subst L
  intro a v stop skip
  exact xer_failure bad room pos odd bound (xer_tiny start coeff (by omega)) stop
    (xer_truncate stop skip dvd)

#print axioms xer_tiny
#print axioms xer_truncate
#print axioms xer_sparse

end FiveSeedForest
