import AnthyllisRoots

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def atyA (p : ℕ) : ℚ := if p%3=2 then 2 else 1

def atyRate (p : ℕ) : ℚ := atyA p/((p:ℚ)-atyA p)

theorem aty_rate {p : ℕ} (big : 8192≤p) : 0≤atyRate p ∧ atyRate p≤3/(p:ℚ) := by
  have high : 8192≤(p:ℚ) := by exact_mod_cast big
  have bound : 0≤atyA p ∧ atyA p≤2 := by unfold atyA;split <;> norm_num
  have den : 0<(p:ℚ)-atyA p := by linarith only [high,bound.2]
  have pos : 0<(p:ℚ) := by linarith only [high]
  refine ⟨div_nonneg bound.1 den.le,(div_le_div_iff₀ den pos).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_right bound.2 pos.le,high,bound.2]

theorem aty_rational (P : ℚ) (high : 3≤P) :
    (1+1/P)^4 ≤ (1+2/P)*(1+1/(P-1))^2 ∧
    (1+1/P)^4 ≤ (1+2/(P-2))^2 := by
  have hp : 0<P := by linarith
  have h1 : 0<P-1 := by linarith
  have h2 : 0<P-2 := by linarith
  have hn : 0≤P-3 := by linarith
  generalize hx : P-3=x at hn
  have eq : P=x+3 := by linarith only [hx]
  constructor <;> field_simp <;> rw [←sub_nonneg,eq] <;> ring_nf <;> positivity

theorem aty_euler {p : ℕ} (pp : p.Prime) (big : 8192≤p) :
    (1+(1:ℚ)/p)^4 ≤ (1+angRate p)*(1+atyRate p)^2 := by
  have high : 3≤(p:ℚ) := by exact_mod_cast (show 3≤p by omega)
  obtain ⟨one,two⟩ := aty_rational p high
  by_cases h : p%3=2
  · have eq : atyA p=2 := if_pos h
    rw [atyRate,eq]
    exact two.trans (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (andm_rate p)))
  have split : p%3=1 := by
    have no : ¬3∣p := fun d => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d)
    omega
  have eq : atyA p=1 := if_neg h
  rw [angRate,aty_roots pp split,Nat.cast_ofNat,atyRate,eq]
  exact one

#print axioms aty_rate
#print axioms aty_rational
#print axioms aty_euler

end FiveSeedForest
