import CalatheaTop

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem clt_result (D : Data n S) (large : 17≤padicValNat 2 n) (d : ℕ) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ T∈ascCandidates S p,(∀ W∈ascCandidates S p,W=T) ∧
        3≤oddCost S T ∧ oddCost S T≤K ∧
        ∃ m : ℕ,1≤m ∧ e≤p^m ∧ m^d≤2^(K-oddCost S T+d*(cltB d+cltCut d)) := by
  intro e K
  obtain ⟨t,tp,dv,big,res,high⟩ := arm_start D large
  have te := Nat.le_of_dvd (by omega : 0<padicValNat 2 n) dv
  have init := arn_start D
  have seed := arn_restrict init dv
  obtain ⟨p,le,pp,pb,pr,ps,comp,paid,x,xp,size,bound⟩ :=
    clt_descent D seed tp big res d
  obtain ⟨m,mp,lim,estimate⟩ := clt_finish D init big dv high paid xp size bound
  have hit := asc_link D pp (show 13≤p by omega) pr ps comp
  have cap : cltCost d n S e≤K+d*(cltB d+cltCut d) := clt_initial D d
  have below : arnCost n S p≤K := arn_cost_mono S (bov_inside ps)
  have floor := clt_lower d n S p
  have loss : cltCost d n S e-cltCost d n S p≤K-arnCost n S p+d*(cltB d+cltCut d) := by omega
  exact ⟨p,le.trans te,pp,pb,pr,ps,comp,arnForest n S p,hit,fun W w => asc_unique w hit,
    avn_result hit,below,m,mp,lim,estimate.trans (Nat.pow_le_pow_right (by decide) loss)⟩

theorem clt_param (D : Data n S) (large : 17≤padicValNat 2 n) (d : ℕ) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ m : ℕ,1≤m ∧ e≤p^m ∧ m^d≤2^(K-3+d*(cltB d+cltCut d)) := by
  intro e K
  obtain ⟨p,le,pp,pb,pr,ps,comp,T,_,_,low,_,m,mp,size,bound⟩ := clt_result D large d
  have loss : K-oddCost S T≤K-3 := by omega
  exact ⟨p,le,pp,pb,pr,ps,comp,m,mp,size,
    bound.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right loss _))⟩

#print axioms clt_result
#print axioms clt_param

end FiveSeedForest
