import ArmeriaResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n B L : ℕ} {S : Finset ℕ}

theorem arm_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let L := oddCost S (sourceForest n S 2)+(hueMersenne (anchorForest n S)).card
    ∃ t Q : ℕ, t≤e ∧ t.Prime ∧ 13≤t ∧ t%6=1 ∧ e≤t^(2^(L-1)) ∧
      2^t+1=3*Q ∧ 1<Q ∧ ¬Q.Prime ∧ Squarefree Q ∧ AphSeed n S t ∧
      (∀ p : ℕ,p.Prime → p∣Q →
        p∈forest (ordinary n S) (2^padicValNat 2 n+1) ∧ orderOf (-2:ZMod p)=t ∧ 2*t<p) ∧
      ∃ r u : ℕ, r.Prime ∧ r∣Q ∧ u.Prime ∧ u∣Q ∧ r≠u ∧ r%8=3 ∧
        ∃ z∈S,z%3=2 ∧ z∣r+1 := by
  intro e L
  obtain ⟨t,le,tp,big,res,seed,comp,size⟩ := arm_result D large
  let Q := (2^t+1)/3
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have hit : 3∣2^t+1 := by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow 2 1
  have eq : 2^t+1=3*Q := (Nat.mul_div_cancel' hit).symm
  have gt : 1<Q := by
    have := Nat.pow_le_pow_right (by decide : 0<2) big
    omega
  have sq : Squarefree Q := (aph_squarefree D seed tp.pos).squarefree_of_dvd
    (by rw [eq];exact dvd_mul_left _ _)
  obtain ⟨r,pr,rd,mod,pay⟩ := aph_paid D seed big ot eq
  obtain ⟨u,pu,ud,ne⟩ := aph_other sq comp pr rd
  exact ⟨t,Q,le,tp,big,res,size,eq,gt,comp,sq,seed,fun _ pp d => aph_factor D seed tp ot eq pp d,
    r,u,pr,rd,pu,ud,ne,mod,pay⟩

-- A finite cap on the budget translates any upper cut on the
-- descended prime into an explicit upper cut on the initial index.
theorem arm_beyond (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)+(hueMersenne (anchorForest n S)).card≤L)
    (exceed : B^(2^(L-1))<padicValNat 2 n) :
    ∃ t Q : ℕ,B<t ∧ t.Prime ∧ t≤padicValNat 2 n ∧ AphSeed n S t ∧
      2^t+1=3*Q ∧ 1<Q ∧ ¬Q.Prime ∧ Squarefree Q := by
  obtain ⟨t,Q,le,tp,_,_,size,eq,gt,comp,sq,seed,_⟩ := arm_complete D large
  refine ⟨t,Q,?_,tp,le,seed,eq,gt,comp,sq⟩
  by_contra! h
  apply (not_le_of_gt exceed)
  exact size.trans ((Nat.pow_le_pow_right tp.pos (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_sub_right cap 1))).trans (Nat.pow_le_pow_left h _))

#print axioms arm_complete
#print axioms arm_beyond

end FiveSeedForest
