import AlnusBox

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- An absolute first moment proportional to the period gives an error
-- proportional to the side length, even when the period is large.
theorem aln_tail {q N : ℕ} {f : ℕ×ℕ → ℚ} {m R : ℚ}
    (qp : 0<q) (size : q≤N) (per : AlnPeriodic q f) (mn : 0≤m) (rn : 0≤R)
    (mass : ∑ z∈alnBox q,f z ≤ (q:ℚ)^2*m) (norm : ∑ z∈alnBox q,|f z| ≤ (q:ℚ)*R) :
    ∑ z∈alnBox N,f z ≤ (N:ℚ)^2*m+3*N*R := by
  let k := N/q
  have low : k*q≤N := Nat.div_mul_le_self N q
  have high : N≤(k+1)*q := ((Nat.div_lt_iff_lt_mul qp).mp (show N/q<k+1 by unfold k;omega)).le
  have bound : (k:ℚ)*q≤N := by exact_mod_cast low
  have sq : ((k:ℚ)*q)^2≤(N:ℚ)^2 := pow_le_pow_left₀ (by positivity) bound 2
  have small : (q:ℚ)≤N := by exact_mod_cast size
  have side : (2*(k:ℚ)+1)*q≤3*N := by linarith only [bound,small]
  apply (aln_boundary per low high).trans
  calc
    _ ≤ (k:ℚ)^2*((q:ℚ)^2*m)+(2*(k:ℚ)+1)*(q*R) :=
      add_le_add (mul_le_mul_of_nonneg_left mass (by positivity))
        (mul_le_mul_of_nonneg_left norm (by positivity))
    _ = ((k:ℚ)*q)^2*m+((2*(k:ℚ)+1)*q)*R := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right sq mn) (mul_le_mul_of_nonneg_right side rn)

#print axioms aln_tail

end FiveSeedForest
