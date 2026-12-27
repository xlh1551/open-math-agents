import AuriniaSeven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b n L M : ℕ} {S T : Finset ℕ}

-- Reachability is one-sided. Extra rows do not affect soundness.
def AurReach (b : ℕ) (rows : Finset AurRow) : Prop :=
  ∀ {p : ℕ} {S T : Finset ℕ}, T∈ascCandidates S p → oddCost S T=2 →
    ∃ r z w d : ℕ, ∃ A : Finset ℕ, ∃ k : ℕ,
      AurContext p S T r z w d ∧ (z,A,k)∈rows ∧ AurState T r w d b A k

theorem aur_begin : AurReach 1 aurInitial := by
  intro p S T m cost
  obtain ⟨r,z,w,d,C,st,init⟩ := aur_first m cost
  refine ⟨r,z,w,d,{w},d,C,?_,st⟩
  exact mem_image.mpr ⟨(z,w,d),init,rfl⟩

theorem aur_next {rows next : Finset AurRow} (old : AurReach b rows)
    (step : ∀ R∈rows,AurMove b R next) : AurReach (b+1) next := by
  intro p S T m cost
  obtain ⟨r,z,w,d,A,k,C,h,st⟩ := old m cost
  obtain ⟨A',k',inext,st'⟩ := aur_move C st (step _ h)
  exact ⟨r,z,w,d,A',k',C,inext,st'⟩

theorem aur_five : AurReach 5 aurRows5 :=
  aur_next (aur_next (aur_next (aur_next aur_begin aur_check2) aur_check3) aur_check4) aur_check5

theorem aur_seven : AurReach 7 aurRows7 :=
  aur_next (aur_next aur_five aur_check6) aur_check7

theorem aur_walk (rows : ℕ → Finset AurRow) (start : rows 1=aurInitial) (pos : 1≤b)
    (steps : ∀ j : ℕ,1≤j → j<b → ∀ R∈rows j,AurMove j R (rows (j+1))) :
    AurReach b (rows b) := by
  have run : ∀ t : ℕ,1≤t → t≤b → AurReach t (rows t) := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base =>
      intro _
      rw [start]
      exact aur_begin
    | succ t ht ih =>
      intro le
      exact aur_next (ih (by omega)) (steps t ht (by omega))
  intro p S T m cost
  exact run b pos le_rfl m cost

theorem aur_result (finish : AurReach b ∅) (m : T∈ascCandidates S p) :
    3≤oddCost S T := by
  have low := ast_result m
  by_contra! h
  obtain ⟨_,_,_,_,_,_,_,hit,_⟩ := finish m (by omega)
  exact notMem_empty _ hit

theorem aur_complete (finish : AurReach b ∅) (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    3≤K ∧ ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧
      ¬(arnU p).Prime ∧ e≤p^(2^(K-3)) := by
  intro e K
  obtain ⟨p,le,pp,_,res,seed,comp,T,m,_,_,cap,size⟩ := asc_complete D large
  have low := aur_result finish m
  have loss : K-oddCost S T≤K-3 := by omega
  exact ⟨low.trans cap,p,le,pp,ast_index m,res,seed,comp,
    size.trans (Nat.pow_le_pow_right pp.pos (Nat.pow_le_pow_right (by decide) loss))⟩

theorem aur_beyond (finish : AurReach b ∅) (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤M)
    (exceed : L^(2^(M-3))<padicValNat 2 n) :
    ∃ p : ℕ,L<p ∧ p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime := by
  obtain ⟨_,p,le,pp,big,res,seed,comp,size⟩ := aur_complete finish D large
  refine ⟨p,?_,le,pp,big,res,seed,comp⟩
  by_contra! h
  exact exceed.not_ge (size.trans ((Nat.pow_le_pow_right pp.pos
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right cap 3))).trans
    (Nat.pow_le_pow_left h _)))

theorem aur_three (finish : AurReach b ∅) (D : Data n S) (large : 17≤padicValNat 2 n)
    (cheap : oddCost S (sourceForest n S 2)≤3) :
    let e := padicValNat 2 n
    oddCost S (sourceForest n S 2)=3 ∧ e.Prime ∧ 31≤e ∧ ¬(arnU e).Prime ∧
      ∃ T∈ascCandidates S e,oddCost S T=3 := by
  intro e
  obtain ⟨p,le,pp,_,_,_,comp,T,m,_,_,cap,size⟩ := asc_complete D large
  have low := aur_result finish m
  have eq : e=p := by
    have zero : oddCost S (sourceForest n S 2)-oddCost S T=0 := by omega
    rw [zero,pow_zero,pow_one] at size
    exact le_antisymm size le
  rw [eq]
  exact ⟨by omega,pp,ast_index m,comp,T,m,by omega⟩

theorem aur_more (finish : AurReach b ∅) (D : Data n S) (large : 17≤padicValNat 2 n)
    (bad : ¬(padicValNat 2 n).Prime ∨ (arnU (padicValNat 2 n)).Prime) :
    4≤oddCost S (sourceForest n S 2) := by
  by_contra! small
  obtain ⟨_,pp,_,comp,_⟩ := aur_three finish D large (by omega)
  exact bad.elim (fun h => h pp) comp

#print axioms aur_begin
#print axioms aur_next
#print axioms aur_five
#print axioms aur_seven
#print axioms aur_walk
#print axioms aur_result
#print axioms aur_complete
#print axioms aur_beyond
#print axioms aur_three
#print axioms aur_more

end FiveSeedForest
