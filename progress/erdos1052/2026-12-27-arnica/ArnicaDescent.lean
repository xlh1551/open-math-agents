import ArnicaPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n a c f p t : ℕ} {S : Finset ℕ}

-- The odd-cost increase along a divisor chain controls the loss when
-- replacing an arbitrary index by its largest prime divisor.
theorem arn_transfer (D : Data n S) (seed : ArnSeed n S c) (big : 13≤a)
    (div : a∣c) (high : ∀ r : ℕ,r.Prime → r∣c → r≤a) (pos : 0<p)
    (size : a≤p^(2^(arnCost n S a-1))) : c≤p^(2^(arnCost n S c-1)) := by
  let x := arnCost n S a
  let y := arnCost n S c
  have low : 0<x := arn_pos D (arn_restrict seed div) big
  have mono : x≤y := arn_cost_div seed div
  have step : 1+(y-x)≤2^(y-x) := by rw [add_comm];exact Nat.lt_two_pow_self
  have cost : 2^(x-1)*(1+(y-x))≤2^(y-1) := calc
    _ ≤ 2^(x-1)*2^(y-x) := Nat.mul_le_mul_left _ step
    _ = 2^(y-1) := by rw [←pow_add,show x-1+(y-x)=y-1 by omega]
  calc
    c ≤ a^(1+(y-x)) := arn_power D seed big div high
    _ ≤ (p^(2^(x-1)))^(1+(y-x)) := Nat.pow_le_pow_left size _
    _ = p^(2^(x-1)*(1+(y-x))) := (pow_mul _ _ _).symm
    _ ≤ p^(2^(y-1)) := Nat.pow_le_pow_right pos cost

theorem arn_lift (big : 13≤p) (split : t=5*f+2) (low : 3≤f)
    (pos : 0<arnCost n S f) (strict : arnCost n S f<arnCost n S t)
    (size : f≤p^(2^(arnCost n S f-1))) : t≤p^(2^(arnCost n S t-1)) := by
  let x := arnCost n S f
  have twice : 2^(x-1)+1≤2^x := by
    have base := Nat.one_le_pow (x-1) 2 (by decide)
    have id : 2^(x-1)*2=2^x := by rw [←pow_succ,Nat.sub_add_cancel (show 1≤x from pos)]
    omega
  have cost : 2^(x-1)+1≤2^(arnCost n S t-1) :=
    twice.trans (Nat.pow_le_pow_right (by decide) (show x≤arnCost n S t-1 by unfold x;omega))
  calc
    t ≤ f*13 := by omega
    _ ≤ p^(2^(x-1))*p := Nat.mul_le_mul size big
    _ = p^(2^(x-1)+1) := by rw [←pow_succ]
    _ ≤ p^(2^(arnCost n S t-1)) := Nat.pow_le_pow_right (by omega) cost

theorem arn_descent (D : Data n S) (seed : ArnSeed n S t) (tp : t.Prime)
    (big : 13≤t) (res : t%6=1) :
    ∃ p : ℕ,p≤t ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      t≤p^(2^(arnCost n S t-1)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases prime : (arnU t).Prime
    · obtain ⟨f,split,low,seven,all,child,strict⟩ := arn_branch D seed big res prime
      obtain ⟨a,ap,dv,high⟩ := arm_peak (show 1<f by omega)
      have af := Nat.le_of_dvd (by omega : 0<f) dv
      have ra := all a dv
      have ne : a≠7 := fun h => seven (h ▸ dv)
      have two := ap.two_le
      have ab : 13≤a := by omega
      have next := arn_restrict child dv
      obtain ⟨p,le,pp,pb,pr,ps,comp,size⟩ := ih a (by omega) next ap ab ra
      have bound := arn_transfer D child ab dv high pp.pos size
      have pos := (arn_pos D next ab).trans_le (arn_cost_div child dv)
      exact ⟨p,by omega,pp,pb,pr,ps,comp,arn_lift pb split low pos strict bound⟩
    refine ⟨t,le_rfl,tp,big,res,seed,prime,?_⟩
    exact (pow_one t).symm.le.trans (Nat.pow_le_pow_right tp.pos (Nat.one_le_pow _ _ (by decide)))

#print axioms arn_transfer
#print axioms arn_lift
#print axioms arn_descent

end FiveSeedForest
