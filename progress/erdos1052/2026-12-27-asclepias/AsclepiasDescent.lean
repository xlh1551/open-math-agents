import AsclepiasLink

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
theorem asc_transfer (D : Data n S) (seed : ArnSeed n S c) (big : 13≤a)
    (div : a∣c) (high : ∀ r : ℕ,r.Prime → r∣c → r≤a) (pos : 0<p)
    (paid : arnCost n S p≤arnCost n S a)
    (size : a≤p^(2^(arnCost n S a-arnCost n S p))) :
    arnCost n S p≤arnCost n S c ∧ c≤p^(2^(arnCost n S c-arnCost n S p)) := by
  let x := arnCost n S a
  let y := arnCost n S c
  let z := arnCost n S p
  have low : z≤x := paid
  have mono : x≤y := arn_cost_div seed div
  refine ⟨low.trans mono,?_⟩
  have step : 1+(y-x)≤2^(y-x) := by rw [add_comm];exact Nat.lt_two_pow_self
  have cost : 2^(x-z)*(1+(y-x))≤2^(y-z) := calc
    _ ≤ 2^(x-z)*2^(y-x) := Nat.mul_le_mul_left _ step
    _ = 2^(y-z) := by rw [←pow_add,show x-z+(y-x)=y-z by omega]
  calc
    c ≤ a^(1+(y-x)) := arn_power D seed big div high
    _ ≤ (p^(2^(x-z)))^(1+(y-x)) := Nat.pow_le_pow_left size _
    _ = p^(2^(x-z)*(1+(y-x))) := (pow_mul _ _ _).symm
    _ ≤ p^(2^(y-z)) := Nat.pow_le_pow_right pos cost

theorem asc_lift (big : 13≤p) (split : t=5*f+2) (low : 3≤f)
    (paid : arnCost n S p≤arnCost n S f) (strict : arnCost n S f<arnCost n S t)
    (size : f≤p^(2^(arnCost n S f-arnCost n S p))) :
    arnCost n S p≤arnCost n S t ∧ t≤p^(2^(arnCost n S t-arnCost n S p)) := by
  refine ⟨paid.trans strict.le,?_⟩
  let x := arnCost n S f-arnCost n S p
  have twice : 2^x+1≤2^(x+1) := by
    have base := Nat.one_le_pow x 2 (by decide)
    rw [pow_succ]
    omega
  have cost : 2^x+1≤2^(arnCost n S t-arnCost n S p) :=
    twice.trans (Nat.pow_le_pow_right (by decide) (by unfold x;omega))
  calc
    t ≤ f*13 := by omega
    _ ≤ p^(2^x)*p := Nat.mul_le_mul size big
    _ = p^(2^x+1) := by rw [←pow_succ]
    _ ≤ p^(2^(arnCost n S t-arnCost n S p)) := Nat.pow_le_pow_right (by omega) cost

theorem asc_descent (D : Data n S) (seed : ArnSeed n S t) (tp : t.Prime)
    (big : 13≤t) (res : t%6=1) :
    ∃ p : ℕ,p≤t ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      arnCost n S p≤arnCost n S t ∧ t≤p^(2^(arnCost n S t-arnCost n S p)) := by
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
      obtain ⟨p,le,pp,pb,pr,ps,comp,paid,size⟩ := ih a (by omega) next ap ab ra
      obtain ⟨floor,bound⟩ := asc_transfer D child ab dv high pp.pos paid size
      exact ⟨p,by omega,pp,pb,pr,ps,comp,asc_lift pb split low floor strict bound⟩
    exact ⟨t,le_rfl,tp,big,res,seed,prime,le_rfl,by simp⟩

#print axioms asc_transfer
#print axioms asc_lift
#print axioms asc_descent

end FiveSeedForest
