import ArnicaDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem arn_witness (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬Nat.Prime ((2^p+1)/3) ∧
      e≤p^(2^(K-1)) := by
  intro e K
  obtain ⟨t,tp,dv,big,res,high⟩ := arm_start D large
  have te := Nat.le_of_dvd (by omega : 0<padicValNat 2 n) dv
  have init := arn_start D
  have seed := arn_restrict init dv
  obtain ⟨p,le,pp,pb,pr,ps,comp,size⟩ := arn_descent D seed tp big res
  have cut := arn_transfer D init big dv high pp.pos size
  have bound := Nat.sub_le_sub_right (arn_initial_bound D) 1
  exact ⟨p,le.trans te,pp,pb,pr,ps,comp,
    cut.trans (Nat.pow_le_pow_right pp.pos (Nat.pow_le_pow_right (by decide) bound))⟩

theorem arn_result (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ AphSeed n S p ∧ ¬Nat.Prime ((2^p+1)/3) ∧
      e≤p^(2^(K-1)) := by
  obtain ⟨p,le,pp,big,res,seed,comp,size⟩ := arn_witness D large
  exact ⟨p,le,pp,big,res,seed.base,comp,size⟩

#print axioms arn_witness
#print axioms arn_result

end FiveSeedForest
