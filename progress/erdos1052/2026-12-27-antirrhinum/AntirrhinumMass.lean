import AntirrhinumFamily

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem atr_truncate {s : ℕ} (sp : 0<s) :
    (∏ p∈andmSet 1 (31*s),(1+atyRate p)) ≤ 2*atrMass s := by
  let S := andmSet 1 (31*s)
  let c (p : ℕ) := Nat.log 2 p+1
  let f (p : ℕ) := max 0 (atyRate p)
  have ok (p : ℕ) (hp : p∈S) : f p=atyRate p :=
    max_eq_right (aty_rate (andm_mem.mp hp).1.2.1).1
  have sm : (∑ p∈S,f p*(c p:ℚ)) ≤ ((64*(31*s):ℕ):ℚ) := by
    have cost := atr_cost S (fun _ hp => (andm_mem.mp hp).1)
    have eq : (∑ p∈S,f p*(c p:ℚ))=(∑ p∈S,atyRate p*(c p:ℚ)) :=
      sum_congr rfl (fun p hp => by rw [ok p hp])
    rw [eq]
    simpa only [c,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using cost
  have upper := andm_truncate f c (fun p => le_max_left _ _) S
    (by positivity : 0<64*(31*s)) sm
  have lhs : (∏ p∈S,(1+f p))=(∏ p∈S,(1+atyRate p)) :=
    prod_congr rfl fun p hp => by rw [ok p hp]
  have rhs : (∑ A∈atrFamily s,∏ p∈A,f p)=atrMass s := by
    apply sum_congr rfl
    intro A ha
    exact prod_congr rfl fun p hp => ok p (mem_powerset.mp (mem_filter.mp ha).1 hp)
  change (∏ p∈S,(1+f p)) ≤ 2*(∑ A∈atrFamily s,∏ p∈A,f p) at upper
  rw [lhs,rhs] at upper
  exact upper

theorem atr_mass {s Z : ℕ} (sp : 0<s) (zp : 0<Z) (cover : AlyCover Z) :
    (s:ℚ)^3*(alyEuler Z)^4 ≤ (2*atrMass s)^2 := by
  refine (aty_product s zp cover).trans (pow_le_pow_left₀ ?_ (atr_truncate sp) 2)
  exact prod_nonneg fun _ hp => add_nonneg (by norm_num) (aty_rate (andm_mem.mp hp).1.2.1).1

#print axioms atr_truncate
#print axioms atr_mass

end FiveSeedForest
