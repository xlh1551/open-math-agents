import BaptisiaTop

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem bap_result (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ T∈ascCandidates S p,(∀ W∈ascCandidates S p,W=T) ∧
        3≤oddCost S T ∧ oddCost S T≤K ∧
        ∃ a : ℕ,2≤a ∧ e^2≤p^a ∧ a^3≤8*3^(K-oddCost S T+1) ∧
          a^5≤3^5*4^(K-oddCost S T+2) := by
  intro e K
  obtain ⟨t,tp,dv,big,res,high⟩ := arm_start D large
  have te := Nat.le_of_dvd (by omega : 0<padicValNat 2 n) dv
  have init := arn_start D
  have seed := arn_restrict init dv
  obtain ⟨p,le,pp,pb,pr,ps,comp,paid,x,xp,size,cube,fifth⟩ :=
    bap_descent D seed tp big res
  obtain ⟨a,ap,lim,cu,fi⟩ := bap_outer D init big dv high paid xp size cube fifth
  have m := asc_link D pp (show 13≤p by omega) pr ps comp
  have cap : arnCost n S e≤K := arn_initial_bound D
  have below := paid.trans (arn_cost_div init dv)
  have loss := Nat.sub_le_sub_right cap (arnCost n S p)
  exact ⟨p,le.trans te,pp,pb,pr,ps,comp,arnForest n S p,m,fun W w => asc_unique w m,
    avn_result m,below.trans cap,a,ap,lim,
    cu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right loss 1))),
    fi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right loss 2)))⟩

theorem bap_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ a : ℕ,2≤a ∧ e^2≤p^a ∧ a^3≤8*3^(K-2) ∧ a^5≤3^5*4^(K-1) := by
  intro e K
  obtain ⟨p,le,pp,pb,pr,ps,comp,T,_,_,low,cap,a,ap,size,cube,fifth⟩ := bap_result D large
  change oddCost S T≤K at cap
  have c : K-oddCost S T+1≤K-2 := by omega
  have f : K-oddCost S T+2≤K-1 := by omega
  exact ⟨p,le,pp,pb,pr,ps,comp,a,ap,size,
    cube.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) c)),
    fifth.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) f))⟩

#print axioms bap_result
#print axioms bap_complete

end FiveSeedForest
