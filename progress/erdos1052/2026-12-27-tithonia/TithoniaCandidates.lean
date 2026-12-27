import TithoniaUnit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {g m k : ℕ} {z n : ℤ}

theorem tth_divisor (gm : g+m=2*(m*k)+1) (mm : m=4*tgtK m)
    (link : z^2*(-(g:ℤ)*n)=(tgtK m:ℤ)*(1-z*2^(m*k))) :
    (g:ℤ)∣1-z*2^(m*k) := by
  have gm' : (g:ℤ)+m=2*(m*k)+1 := by exact_mod_cast gm
  have mm' : (m:ℤ)=4*tgtK m := by exact_mod_cast mm
  refine ⟨(1-z*2^(m*k))+4*(2*k-1)*z^2*n,?_⟩
  linear_combination -(1-z*2^(m*k))*gm' -
    (2*k-1)*(1-z*2^(m*k))*mm' + 4*(2*k-1)*link

theorem tth_high (mp : 0<m) (kp : 2≤k) (rows : m≤512 ∨ ¬64∣m)
    (four : 4^(k+1)∣m) (gm : g+m=2*(m*k)+1)
    (hz : z=2^k ∨ z= -(2^k)) (dv : (g:ℤ)∣1-z*2^(m*k)) : False := by
  have dm : 64∣m := (pow_dvd_pow 4 (show 3≤k+1 by omega)).trans four
  have bound := rows.resolve_right (not_not.mpr dm)
  have cases : k=2 ∨ k=3 := by
    by_contra! bad
    have many : 1024∣m := (pow_dvd_pow 4 (show 5≤k+1 by omega)).trans four
    omega
  rcases cases with rfl|rfl
  · have small : m=64 ∨ m=128 ∨ m=192 ∨ m=256 ∨ m=320 ∨ m=384 ∨ m=448 ∨ m=512 := by omega
    have gg : g=3*m+1 := by omega
    rw [gg] at dv
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hz with rfl|rfl <;> revert dv <;> decide +kernel
  have dm' : 256∣m := four
  have small : m=256 ∨ m=512 := by omega
  have gg : g=5*m+1 := by omega
  rw [gg] at dv
  rcases small with rfl|rfl <;> rcases hz with rfl|rfl <;> revert dv <;> decide +kernel

#print axioms tth_divisor
#print axioms tth_high

end FiveSeedForest
