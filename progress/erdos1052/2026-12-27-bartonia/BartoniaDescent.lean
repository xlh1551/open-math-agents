import BartoniaPower
import BartoniaNumber

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t : ℕ} {S : Finset ℕ}

theorem bto_descent (D : Data n S) (seed : ArnSeed n S t) (tp : t.Prime)
    (big : 13≤t) (res : t%6=1) :
    ∃ p : ℕ,p≤t ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      arnCost n S p≤arnCost n S t ∧
      ∃ x : ℕ,2≤x ∧ t^2≤p^x ∧ (x+1)^6≤3^6*3^(arnCost n S t-arnCost n S p) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases prime : (arnU t).Prime
    · obtain ⟨f,a,k,split,af,ap,ab,ra,next,kp,lift,paid⟩ := bto_branch D seed big res prime
      obtain ⟨p,le,pp,pb,pr,ps,comp,floor,x,xp,size,bound⟩ := ih a (by omega) next ap ab ra
      have high := Nat.mul_le_mul xp kp
      refine ⟨p,by omega,pp,pb,pr,ps,comp,by omega,x*k+1,by omega,
        bap_square pb split (ab.trans af) size lift,?_⟩
      let m := arnCost n S a-arnCost n S p
      have room : m+2*k≤arnCost n S t-arnCost n S p := by unfold m;omega
      calc
        (x*k+1+1)^6 = (x*k+2)^6 := rfl
        _ ≤ (x+1)^6*3^(2*k) := bto_grow xp kp
        _ ≤ 3^6*3^m*3^(2*k) := Nat.mul_le_mul_right _ bound
        _ = 3^6*3^(m+2*k) := by rw [pow_add 3 m (2*k),mul_assoc]
        _ ≤ 3^6*3^(arnCost n S t-arnCost n S p) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)
    have localTest := asc_link D tp big res seed prime
    exact ⟨t,le_rfl,tp,ast_index localTest,res,seed,prime,le_rfl,2,le_rfl,le_rfl,by simp⟩

#print axioms bto_descent

end FiveSeedForest
