import BaptisiaGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t : ℕ} {S : Finset ℕ}

-- At a single-root prime, two units pay for the shift t=5*f+2.
-- Each additional unit pays for one extra power in f≤a^k.
theorem bap_descent (D : Data n S) (seed : ArnSeed n S t) (tp : t.Prime)
    (big : 13≤t) (res : t%6=1) :
    ∃ p : ℕ,p≤t ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      arnCost n S p≤arnCost n S t ∧
      ∃ x : ℕ,2≤x ∧ t^2≤p^x ∧ x^3≤8*3^(arnCost n S t-arnCost n S p) ∧
        (x+1)^5≤3^5*4^(arnCost n S t-arnCost n S p) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases prime : (arnU t).Prime
    · obtain ⟨f,split,low,seven,all,child,paid⟩ := bap_branch D seed big res prime
      obtain ⟨a,ap,dv,high⟩ := arm_peak (show 1<f by omega)
      have af := Nat.le_of_dvd (by omega : 0<f) dv
      have ra := all a dv
      have ne : a≠7 := fun h => seven (h ▸ dv)
      have two := ap.two_le
      have ab : 13≤a := by omega
      have next := arn_restrict child dv
      obtain ⟨p,le,pp,pb,pr,ps,comp,floor,x,xp,size,cube,fifth⟩ :=
        ih a (by omega) next ap ab ra
      let k := 1+(arnCost n S f-arnCost n S a)
      have lift : f≤a^k := arn_power D child ab dv high
      have mono := arn_cost_div child dv
      have room : (arnCost n S a-arnCost n S p)+(k+1)≤arnCost n S t-arnCost n S p :=
        by unfold k;omega
      obtain ⟨low',bound,bound'⟩ := bap_account xp (by unfold k;omega : 1≤k) room cube fifth
      exact ⟨p,by omega,pp,pb,pr,ps,comp,by omega,x*k+1,low',
        bap_square pb split (ab.trans af) size lift,bound,bound'⟩
    have localTest := asc_link D tp big res seed prime
    exact ⟨t,le_rfl,tp,ast_index localTest,res,seed,prime,le_rfl,
      2,le_rfl,le_rfl,by simp,by simp⟩

#print axioms bap_descent

end FiveSeedForest
