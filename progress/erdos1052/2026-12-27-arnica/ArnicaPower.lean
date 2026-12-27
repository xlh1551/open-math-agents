import ArnicaShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n a c t : ℕ} {S : Finset ℕ}

theorem arn_pos (D : Data n S) (seed : ArnSeed n S t) (big : 13≤t) :
    0<arnCost n S t := by
  obtain ⟨r,rp,rd,_,z,zm,_,zd⟩ := aph_paid D seed.base big seed.odd (arn_identity seed.odd)
  have ro := aph_ordinary D (by omega : 0<t) seed.base.dvd seed.base.clean rp
    (rd.trans (arn_factor seed.odd))
  have rm : r∈arnForest n S t := mem_filter.mpr ⟨ro,r,ro,rd,Relation.ReflTransGen.refl⟩
  unfold arnCost
  rw [cost_by_vertex]
  exact (arc_paid D zm zd).trans_le
    (single_le_sum (f:=fun p => oddCost S {p}) (fun _ _ => Nat.zero_le _) rm)

theorem arn_cost_div (seed : ArnSeed n S c) (div : a∣c) :
    arnCost n S a≤arnCost n S c :=
  arn_cost_mono S (arn_mono _ (arn_div seed.odd div))

-- Keep the largest prime a throughout. At each proper restriction that
-- retains a the charge decreases by at least one.
theorem arn_power (D : Data n S) (seed : ArnSeed n S c) (big : 13≤a)
    (div : a∣c) (high : ∀ p : ℕ,p.Prime → p∣c → p≤a) :
    c≤a^(1+(arnCost n S c-arnCost n S a)) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases eq : c=a
    · rw [eq,Nat.sub_self,add_zero,pow_one]
    obtain ⟨d,hd⟩ := div
    have ne : d≠1 := by intro h;rw [h,mul_one] at hd;exact eq hd
    have pp := Nat.minFac_prime ne
    obtain ⟨u,hu⟩ := Nat.minFac_dvd d
    let b := a*u
    have split : c=d.minFac*b := calc
      c = a*d := hd
      _ = a*(d.minFac*u) := congrArg (a*·) hu
      _ = d.minFac*b := by unfold b;ring
    have cp : 0<c := by have := Nat.odd_iff.mp seed.odd;omega
    have bp : 0<b := by
      by_contra! bad
      rw [show b=0 by omega,mul_zero] at split
      omega
    have low : a∣b := dvd_mul_right _ _
    have ab := Nat.le_of_dvd bp low
    have dv : b∣c := by rw [split];exact dvd_mul_left _ _
    have small : b<c := calc
      b = 1*b := (one_mul b).symm
      _ < d.minFac*b := Nat.mul_lt_mul_of_pos_right pp.one_lt bp
      _ = c := split.symm
    have cut := high _ pp (by rw [split];exact dvd_mul_right _ _)
    have child := arn_restrict seed dv
    have next := ih b small child low (fun p pr hit => high p pr (hit.trans dv))
    have decrease := arn_strict D seed (by omega : 3≤b) small dv
    have floor := arn_cost_div child low
    calc
      c = d.minFac*b := split
      _ ≤ a*a^(1+(arnCost n S b-arnCost n S a)) := Nat.mul_le_mul cut next
      _ = a^((1+(arnCost n S b-arnCost n S a))+1) := by rw [←pow_succ']
      _ ≤ a^(1+(arnCost n S c-arnCost n S a)) := Nat.pow_le_pow_right (by omega) (by omega)

#print axioms arn_pos
#print axioms arn_cost_div
#print axioms arn_power

end FiveSeedForest
