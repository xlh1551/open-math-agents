import AndromedaMoment
import AndromedaCost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem andm_size (A : Finset ℕ) :
    (∏ p∈A,p) ≤ 2^(∑ p∈A,(Nat.log 2 p+1)) := by
  rw [←prod_pow_eq_pow_sum]
  exact prod_le_prod' fun p _ => (Nat.lt_pow_succ_log_self (by decide) p).le

theorem andm_euler {r : ℕ} (S : Finset ℕ)
    (pr : ∀ p∈S, Nat.Prime p ∧ 256≤p ∧ p≤2^(2*r)) (rp : 0<r) :
    (∏ p∈S,(1+angRate p)) ≤ 4096*(r:ℚ) := by
  let c (p : ℕ) := Nat.log 2 p+1
  let D := S.powerset.filter fun A => (∑ p∈A,c p) ≤ 2*(32*r)
  have sm : (∑ p∈S, angRate p*(c p:ℚ)) ≤ ((32*r:ℕ):ℚ) := by
    simpa only [c,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using andm_cost S pr
  have m : (∏ p∈S,(1+angRate p)) ≤ 2*(∑ A∈D, ∏ p∈A,angRate p) :=
    andm_truncate angRate c andm_rate S (by positivity : 0<32*r) sm
  have prime : ∀ A∈D, ∀ p∈A,Nat.Prime p ∧ 3<p := by
    intro A hA p hp
    obtain ⟨pp,lo,_⟩ := pr p (mem_powerset.mp (mem_filter.mp hA).1 hp)
    exact ⟨pp,by omega⟩
  have small : ∀ A∈D,(∏ p∈A,p) ≤ 2^(2*(32*r)) := by
    intro A hA
    exact (andm_size A).trans (Nat.pow_le_pow_right (by decide) (mem_filter.mp hA).2)
  have mass : (∑ A∈D,∏ p∈A,angRate p) ≤ 9*(1+2*((2*(32*r):ℕ):ℚ)) := ang_mass prime small
  have rq : (1:ℚ)≤r := by exact_mod_cast (show 1≤r from rp)
  push_cast at mass
  linarith only [m,mass,rq]

#print axioms andm_size
#print axioms andm_euler

end FiveSeedForest
