import CalatheaStrict

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n d t f a b F G k L : ℕ} {S T W V : Finset ℕ}

theorem clt_top (D : Data n S) (seed : ArnSeed n S f) (big : 13≤a)
    (div : a∣f) (high : ∀ p : ℕ,p.Prime → p∣f → p≤a) (d : ℕ) :
    ∃ k : ℕ,1≤k ∧ f≤a^k ∧ cltCost d n S a+d*(k-1)≤cltCost d n S f := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases eq : f=a
    · subst f
      exact ⟨1,le_rfl,by rw [pow_one],by simp⟩
    obtain ⟨m,hm⟩ := div
    have ne : m≠1 := by intro h;rw [h,mul_one] at hm;exact eq hm
    have pp := Nat.minFac_prime ne
    obtain ⟨u,hu⟩ := Nat.minFac_dvd m
    let c := a*u
    have split : f=m.minFac*c := calc
      f = a*m := hm
      _ = a*(m.minFac*u) := congrArg (a*·) hu
      _ = m.minFac*c := by unfold c;ring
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
      _ < m.minFac*c := Nat.mul_lt_mul_of_pos_right pp.one_lt cp
      _ = f := split.symm
    have cut := high _ pp (by rw [split];exact dvd_mul_right _ _)
    obtain ⟨k,kp,lift,left⟩ :=
      ih c small (arn_restrict seed dv) low (fun p pr hit => high p pr (hit.trans dv))
    have inc := clt_strict D seed (big.trans ac) small dv d
    refine ⟨k+1,by omega,?_,?_⟩
    · rw [split,pow_succ']
      exact Nat.mul_le_mul cut lift
    have add := Nat.add_le_add_right left d
    rw [add_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel kp] at add
    rw [Nat.add_sub_cancel]
    exact add.trans inc

theorem clt_branch (D : Data n S) (seed : ArnSeed n S t) (big : 13≤t)
    (res : t%6=1) (qp : (arnU t).Prime) (d : ℕ) :
    ∃ f a k : ℕ,t=5*f+2 ∧ a≤f ∧ a.Prime ∧ 13≤a ∧ a%6=1 ∧ ArnSeed n S a ∧
      1≤k ∧ f≤a^k ∧ cltCost d n S a+d*k≤cltCost d n S t := by
  obtain ⟨f,split,low,seven,all,child,_⟩ := arn_branch D seed big res qp
  have paid := clt_shift D seed split qp child low all d
  obtain ⟨a,ap,dv,high⟩ := arm_peak (show 1<f by omega)
  have af := Nat.le_of_dvd (by omega : 0<f) dv
  have ra := all a dv
  have ne : a≠7 := fun h => seven (h ▸ dv)
  have two := ap.two_le
  have ab : 13≤a := by omega
  obtain ⟨k,kp,lift,left⟩ := clt_top D child ab dv high d
  have add := Nat.add_le_add_right left d
  rw [add_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel kp] at add
  exact ⟨f,a,k,split,af,ap,ab,ra,arn_restrict child dv,kp,lift,add.trans paid⟩

theorem clt_outer (d k : ℕ) (kp : 1≤k) : k^d≤2^(d*(k-1)) := by
  have le : k≤2^(k-1) := by
    have : k-1<2^(k-1) := Nat.lt_two_pow_self
    omega
  rw [Nat.mul_comm d,pow_mul]
  exact Nat.pow_le_pow_left le _

#print axioms clt_top
#print axioms clt_branch
#print axioms clt_outer

end FiveSeedForest
