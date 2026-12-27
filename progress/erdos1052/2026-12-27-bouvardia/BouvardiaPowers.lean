import BouvardiaSetup

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b F q r z : ℕ} {S T : Finset ℕ}

-- The outer chain only has U. Inside a single-root step the same
-- choices also control H whenever the complementary seed is available.
theorem bov_power (D : Data n S) (seed : ArnSeed n S f) (big : 13≤a)
    (div : a∣f) (high : ∀ p : ℕ,p.Prime → p∣f → p≤a) :
    ∃ k : ℕ,1≤k ∧ f≤a^k ∧ bovU n S a+2*(k-1)≤bovU n S f ∧
      (BtoSeed n S f → 1+2*(k-1)≤bovH n S f) := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases eq : f=a
    · subst f
      refine ⟨1,le_rfl,by rw [pow_one],by simp,?_⟩
      intro more
      have pos := bto_positive D more (by omega)
      unfold bovH
      omega
    obtain ⟨d,hd⟩ := div
    have ne : d≠1 := by intro h;rw [h,mul_one] at hd;exact eq hd
    have pp := Nat.minFac_prime ne
    obtain ⟨u,hu⟩ := Nat.minFac_dvd d
    let c := a*u
    have split : f=d.minFac*c := calc
      f = a*d := hd
      _ = a*(d.minFac*u) := congrArg (a*·) hu
      _ = d.minFac*c := by unfold c;ring
    have fp : 0<f := by have := Nat.odd_iff.mp seed.odd;omega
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
      ih c small (arn_restrict seed dv) low (fun p pr hit => high p pr (hit.trans dv))
    have inc := bov_strictU D seed (big.trans ac) small dv
    refine ⟨k+1,by omega,?_,by omega,?_⟩
    · rw [split,pow_succ']
      exact Nat.mul_le_mul cut lift
    intro more
    have lower := right (bto_restrict D more dv)
    have rise := bov_strictH D more (big.trans ac) small dv
    omega

theorem bov_top (D : Data n S) (seed : ArnSeed n S f) (big : 13≤a)
    (div : a∣f) (high : ∀ p : ℕ,p.Prime → p∣f → p≤a) :
    ∃ k : ℕ,1≤k ∧ f≤a^k ∧ bovU n S a+2*(k-1)≤bovU n S f := by
  obtain ⟨k,kp,lift,bound,_⟩ := bov_power D seed big div high
  exact ⟨k,kp,lift,bound⟩

theorem bov_branch (D : Data n S) (seed : ArnSeed n S t) (big : 13≤t)
    (res : t%6=1) (qp : (arnU t).Prime) :
    ∃ f a k : ℕ,t=5*f+2 ∧ a≤f ∧ a.Prime ∧ 13≤a ∧ a%6=1 ∧ ArnSeed n S a ∧
      1≤k ∧ f≤a^k ∧ bovU n S a+(4*k-2)≤bovU n S t := by
  obtain ⟨f,split,low,seven,all,child,_⟩ := arn_branch D seed big res qp
  obtain ⟨sibling,paid⟩ := bov_setup D seed split qp child all
  obtain ⟨a,ap,dv,high⟩ := arm_peak (show 1<f by omega)
  have af := Nat.le_of_dvd (by omega : 0<f) dv
  have ra := all a dv
  have ne : a≠7 := fun h => seven (h ▸ dv)
  have two := ap.two_le
  have ab : 13≤a := by omega
  obtain ⟨k,kp,lift,left,right⟩ := bov_power D child ab dv high
  have extra := right sibling
  exact ⟨f,a,k,split,af,ap,ab,ra,arn_restrict child dv,kp,lift,by omega⟩

#print axioms bov_power
#print axioms bov_top
#print axioms bov_branch

end FiveSeedForest
