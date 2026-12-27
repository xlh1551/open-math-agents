import AstrantiaResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n A B : ℕ} {S : Finset ℕ}

theorem ast_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    2≤K ∧ ∃ p : ℕ,p≤e ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ ArnSeed n S p ∧
      ¬(arnU p).Prime ∧ e≤p^(2^(K-2)) := by
  intro e K
  obtain ⟨p,le,pp,big,res,seed,comp,T,m,_,_,cap,size⟩ := asc_complete D large
  have low := ast_result m
  have loss : K-oddCost S T≤K-2 := by omega
  exact ⟨low.trans cap,p,le,pp,big,res,seed,comp,
    size.trans (Nat.pow_le_pow_right pp.pos (Nat.pow_le_pow_right (by decide) loss))⟩

theorem ast_beyond (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤A)
    (exceed : B^(2^(A-2))<padicValNat 2 n) :
    ∃ p : ℕ,B<p ∧ p≤padicValNat 2 n ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime := by
  obtain ⟨_,p,le,pp,big,res,seed,comp,size⟩ := ast_complete D large
  refine ⟨p,?_,le,pp,big,res,seed,comp⟩
  by_contra! h
  exact exceed.not_ge (size.trans ((Nat.pow_le_pow_right pp.pos
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right cap 2))).trans
    (Nat.pow_le_pow_left h _)))

theorem ast_two (D : Data n S) (large : 17≤padicValNat 2 n)
    (cheap : oddCost S (sourceForest n S 2)≤2) :
    let e := padicValNat 2 n
    oddCost S (sourceForest n S 2)=2 ∧ e.Prime ∧ ¬(arnU e).Prime ∧
      ∃ T∈ascCandidates S e,oddCost S T=2 := by
  intro e
  obtain ⟨p,le,pp,_,_,_,comp,T,m,_,_,cap,size⟩ := asc_complete D large
  have low := ast_result m
  have eq : e=p := by
    have zero : oddCost S (sourceForest n S 2)-oddCost S T=0 := by omega
    rw [zero,pow_zero,pow_one] at size
    exact le_antisymm size le
  rw [eq]
  exact ⟨by omega,pp,comp,T,m,by omega⟩

theorem ast_three (D : Data n S) (large : 17≤padicValNat 2 n)
    (bad : ¬(padicValNat 2 n).Prime ∨ (arnU (padicValNat 2 n)).Prime) :
    3≤oddCost S (sourceForest n S 2) := by
  by_contra! small
  obtain ⟨_,pp,comp,_⟩ := ast_two D large (by omega)
  exact bad.elim (fun h => h pp) comp

#print axioms ast_complete
#print axioms ast_beyond
#print axioms ast_two
#print axioms ast_three

end FiveSeedForest
