import BouvardiaTop

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem bov_result (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ T∈ascCandidates S p,(∀ W∈ascCandidates S p,W=T) ∧
        3≤oddCost S T ∧ oddCost S T≤K ∧
        ∃ a : ℕ,2≤a ∧ e^2≤p^a ∧ a^6≤64*4^6*2^(K+2-(oddCost S T+bovMark T)) := by
  intro e K
  obtain ⟨t,tp,dv,big,res,high⟩ := arm_start D large
  have te := Nat.le_of_dvd (by omega : 0<padicValNat 2 n) dv
  have init := arn_start D
  have seed := arn_restrict init dv
  obtain ⟨p,le,pp,pb,pr,ps,comp,paid,x,xp,size,six⟩ :=
    bov_descent D seed tp big res
  obtain ⟨a,ap,lim,sixth⟩ := bov_finish D init big dv high paid xp size six
  have m := asc_link D pp (show 13≤p by omega) pr ps comp
  have cap : bovU n S e≤K+2 := bov_initial D
  have below := arn_cost_mono S (bov_inside ps)
  have loss := Nat.sub_le_sub_right cap (bovU n S p)
  exact ⟨p,le.trans te,pp,pb,pr,ps,comp,arnForest n S p,m,fun W w => asc_unique w m,
    avn_result m,below,a,ap,lim,
    sixth.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) loss))⟩

theorem bov_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ a : ℕ,2≤a ∧ e^2≤p^a ∧ a^6≤64*4^6*2^(K-1) := by
  intro e K
  obtain ⟨p,le,pp,pb,pr,ps,comp,T,_,_,low,_,a,ap,size,six⟩ := bov_result D large
  have c : K+2-(oddCost S T+bovMark T)≤K-1 := by omega
  exact ⟨p,le,pp,pb,pr,ps,comp,a,ap,size,
    six.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) c))⟩

#print axioms bov_result
#print axioms bov_complete

end FiveSeedForest
