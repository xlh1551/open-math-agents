import CallunaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem cln_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ u : ℕ,e≤p^(2^u) ∧ u^7≤5^7*K^6 := by
  intro e K
  by_cases start : 128≤K
  · obtain ⟨p,le,pp,pb,pr,ps,comp,m,_,size,bound⟩ := cln_param D large (clnScale K)
    obtain ⟨dp,low,high⟩ := cln_budget start
    obtain ⟨u,lim,rate⟩ := cln_rate dp low high bound
    exact ⟨p,le,pp,pb,pr,ps,comp,u,size.trans (Nat.pow_le_pow_right pp.pos lim),rate⟩
  obtain ⟨_,p,le,pp,pb,pr,ps,comp,size⟩ := avn_complete D large
  refine ⟨p,le,pp,pb,pr,ps,comp,K-3,size,?_⟩
  calc
    _ ≤ K^7 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    _ = K*K^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

#print axioms cln_complete

end FiveSeedForest
