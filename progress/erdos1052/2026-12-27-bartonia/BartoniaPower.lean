import BartoniaCost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b : ℕ} {S : Finset ℕ}

-- The same divisor chain gives a unit of strict increase on each side.
theorem bto_power (D : Data n S) (seed : BtoSeed n S f) (big : 13≤a)
    (div : a∣f) (high : ∀ p : ℕ,p.Prime → p∣f → p≤a) :
    ∃ k : ℕ,1≤k ∧ f≤a^k ∧ arnCost n S a+k≤arnCost n S f+1 ∧ k≤btoCost n S f := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases eq : f=a
    · subst f
      exact ⟨1,le_rfl,by rw [pow_one],le_rfl,bto_positive D seed (by omega)⟩
    obtain ⟨d,hd⟩ := div
    have ne : d≠1 := by intro h;rw [h,mul_one] at hd;exact eq hd
    have pp := Nat.minFac_prime ne
    obtain ⟨u,hu⟩ := Nat.minFac_dvd d
    let c := a*u
    have split : f=d.minFac*c := calc
      f = a*d := hd
      _ = a*(d.minFac*u) := congrArg (a*·) hu
      _ = d.minFac*c := by unfold c;ring
    have fp : 0<f := by have := Nat.odd_iff.mp seed.child.odd;omega
    have cp : 0<c := by
      by_contra! bad
      rw [show c=0 by omega,mul_zero] at split
      omega
    have low : a∣c := dvd_mul_right _ _
    have ac := Nat.le_of_dvd cp low
    have dv : c∣f := by rw [split];exact dvd_mul_left _ _
    have small : c<f := calc
      c = 1*c := (one_mul c).symm
      _ < d.minFac*c := Nat.mul_lt_mul_of_pos_right pp.one_lt cp
      _ = f := split.symm
    have cut := high _ pp (by rw [split];exact dvd_mul_right _ _)
    obtain ⟨k,kp,lift,left,right⟩ :=
      ih c small (bto_restrict D seed dv) low (fun p pr hit => high p pr (hit.trans dv))
    have inc := arn_strict D seed.child (by omega : 3≤c) small dv
    have more := bto_strict D seed (by omega : 3≤c) small dv
    refine ⟨k+1,by omega,?_,by omega,by omega⟩
    rw [split,pow_succ']
    exact Nat.mul_le_mul cut lift

theorem bto_branch (D : Data n S) (seed : ArnSeed n S t) (big : 13≤t)
    (res : t%6=1) (qp : (arnU t).Prime) :
    ∃ f a k : ℕ,t=5*f+2 ∧ a≤f ∧ a.Prime ∧ 13≤a ∧ a%6=1 ∧ ArnSeed n S a ∧
      1≤k ∧ f≤a^k ∧ arnCost n S a+2*k≤arnCost n S t := by
  obtain ⟨f,split,low,seven,all,child,_⟩ := arn_branch D seed big res qp
  obtain ⟨sibling,paid⟩ := bto_setup D seed split qp child all
  obtain ⟨a,ap,dv,high⟩ := arm_peak (show 1<f by omega)
  have af := Nat.le_of_dvd (by omega : 0<f) dv
  have ra := all a dv
  have ne : a≠7 := fun h => seven (h ▸ dv)
  have two := ap.two_le
  have ab : 13≤a := by omega
  obtain ⟨k,kp,lift,left,right⟩ := bto_power D sibling ab dv high
  exact ⟨f,a,k,split,af,ap,ab,ra,arn_restrict child dv,kp,lift,by omega⟩

#print axioms bto_power
#print axioms bto_branch

end FiveSeedForest
