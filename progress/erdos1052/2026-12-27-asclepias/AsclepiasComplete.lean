import AsclepiasDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n B A : ℕ} {S : Finset ℕ}

-- Retain the cost of the final prime forest on the right side.
theorem asc_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ T∈ascCandidates S p, (∀ W∈ascCandidates S p,W=T) ∧
        0<oddCost S T ∧ oddCost S T≤K ∧ e≤p^(2^(K-oddCost S T)) := by
  intro e K
  obtain ⟨t,tp,dv,big,res,high⟩ := arm_start D large
  have te := Nat.le_of_dvd (by omega : 0<padicValNat 2 n) dv
  have init := arn_start D
  have seed := arn_restrict init dv
  obtain ⟨p,le,pp,pb,pr,ps,comp,paid,size⟩ := asc_descent D seed tp big res
  obtain ⟨below,bound⟩ := asc_transfer D init big dv high pp.pos paid size
  have m := asc_link D pp pb pr ps comp
  have cap := arn_initial_bound D
  have loss := Nat.sub_le_sub_right cap (arnCost n S p)
  exact ⟨p,le.trans te,pp,pb,pr,ps,comp,arnForest n S p,m,fun W w => asc_unique w m,
    arn_pos D ps pb,below.trans cap,
    bound.trans (Nat.pow_le_pow_right pp.pos (Nat.pow_le_pow_right (by decide) loss))⟩

-- Only one prime index and its local forest are needed to violate
-- the proposed estimate. The local test itself makes no reference to n.
theorem asc_escape (D : Data n S) (large : 17≤padicValNat 2 n)
    (high : B^(2^oddCost S (sourceForest n S 2))<padicValNat 2 n) :
    ∃ p : ℕ,p≤padicValNat 2 n ∧ ∃ T∈ascCandidates S p,
      oddCost S T≤oddCost S (sourceForest n S 2) ∧ B^(2^oddCost S T)<p := by
  obtain ⟨p,le,_,_,_,_,_,T,m,_,_,cap,size⟩ := asc_complete D large
  refine ⟨p,le,T,m,cap,?_⟩
  by_contra! bad
  have cut := size.trans (Nat.pow_le_pow_left bad _)
  rw [←pow_mul,←pow_add,Nat.add_sub_of_le cap] at cut
  exact high.not_ge cut

theorem asc_reduce (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤A)
    (localBound : ∀ p : ℕ,∀ T∈ascCandidates S p,oddCost S T≤A → p≤B^(2^oddCost S T)) :
    padicValNat 2 n≤B^(2^oddCost S (sourceForest n S 2)) := by
  by_contra! high
  obtain ⟨p,_,T,m,le,bad⟩ := asc_escape D large high
  exact bad.not_ge (localBound p T m (le.trans cap))

theorem asc_uniform (D : Data n S) (large : 17≤padicValNat 2 n)
    (localBound : ∀ p : ℕ,∀ T∈ascCandidates S p,p≤B^(2^oddCost S T)) :
    padicValNat 2 n≤B^(2^oddCost S (sourceForest n S 2)) :=
  asc_reduce D large le_rfl (fun p T m _ => localBound p T m)

-- An empty initial segment of the local test excludes the corresponding
-- initial segment of possible exponents without any odd-cost assumption.
theorem asc_exclude (D : Data n S) (large : 17≤padicValNat 2 n)
    (empty : ∀ p : ℕ,13≤p → p≤B → p.Prime → p%6=1 → ascCandidates S p=∅) :
    B<padicValNat 2 n := by
  obtain ⟨p,le,pp,big,res,_,_,T,m,_⟩ := asc_complete D large
  by_contra! h
  rw [empty p big (le.trans h) pp res] at m
  exact notMem_empty _ m

theorem asc_capped (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤A) (pos : 0<B)
    (localBound : ∀ p : ℕ,∀ T∈ascCandidates S p,oddCost S T≤A → p≤B^(2^oddCost S T)) :
    padicValNat 2 n≤B^(2^A) :=
  (asc_reduce D large cap localBound).trans
    (Nat.pow_le_pow_right pos (Nat.pow_le_pow_right (by decide) cap))

-- At cost one, descent cannot lose even a single index.
theorem asc_one (D : Data n S) (large : 17≤padicValNat 2 n)
    (cheap : oddCost S (sourceForest n S 2)≤1) :
    let e := padicValNat 2 n
    e.Prime ∧ ¬(arnU e).Prime ∧
      ∃ T∈ascCandidates S e,oddCost S T=1 := by
  intro e
  obtain ⟨p,le,pp,_,_,_,comp,T,m,_,pos,cap,size⟩ := asc_complete D large
  have eq : e=p := by
    have zero : oddCost S (sourceForest n S 2)-oddCost S T=0 := by omega
    rw [zero,pow_zero,pow_one] at size
    exact le_antisymm size le
  rw [eq]
  exact ⟨pp,comp,T,m,by omega⟩

#print axioms asc_complete
#print axioms asc_escape
#print axioms asc_reduce
#print axioms asc_uniform
#print axioms asc_exclude
#print axioms asc_capped
#print axioms asc_one

end FiveSeedForest
