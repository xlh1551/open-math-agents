import ArmeriaDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t p R b e L : ℕ} {S : Finset ℕ}

theorem arm_finish (upper : e≤t^R) (pos : 0<R) (budget : R+b≤L)
    (bp : 0<p) (size : t≤p^(2^b)) : e≤p^(2^(L-1)) := by
  have little : R≤2^(R-1) := by
    have := Nat.lt_two_pow_self (n:=R-1)
    omega
  have cost : 2^b*R≤2^(L-1) := calc
    _ ≤ 2^b*2^(R-1) := Nat.mul_le_mul_left _ little
    _ = 2^(b+(R-1)) := (pow_add _ _ _).symm
    _ ≤ 2^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    e ≤ t^R := upper
    _ ≤ (p^(2^b))^R := Nat.pow_le_pow_left size _
    _ = p^(2^b*R) := (pow_mul _ _ _).symm
    _ ≤ p^(2^(L-1)) := Nat.pow_le_pow_right bp cost

theorem arm_result (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let L := oddCost S (sourceForest n S 2)+(hueMersenne (anchorForest n S)).card
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ AphSeed n S p ∧ ¬Nat.Prime ((2^p+1)/3) ∧
      e≤p^(2^(L-1)) := by
  intro e L
  obtain ⟨t,tp,dv,big,res,high⟩ := arm_start D large
  have oe : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have te := Nat.le_of_dvd (by omega : 0<padicValNat 2 n) dv
  have init := aph_initial D
  have seed := aph_restrict init oe dv
  obtain ⟨p,le,pp,pb,pr,ps,comp,Y,inc,cost,_,size⟩ := arm_descent D seed tp big res
  have sq := aph_squarefree D init (by omega)
  have upper := arm_power tp.pos oe sq high
  have pos := arc_rank_pos D init (by omega) oe
  have budget := (Nat.add_le_add_right (card_le_card (arc_roots D))
    (∑ q∈Y,(ordinaryChildren (anchorForest n S) q).card)).trans (arc_budget D inc cost)
  exact ⟨p,le.trans te,pp,pb,pr,ps,comp,arm_finish upper pos budget pp.pos size⟩

#print axioms arm_finish
#print axioms arm_result

end FiveSeedForest
