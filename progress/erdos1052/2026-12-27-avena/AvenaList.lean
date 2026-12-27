import AvenaProducts

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p r z w d k b : ℕ} {S T A : Finset ℕ} {xs : List ℕ}

abbrev AvnRow := ℕ × List ℕ × ℕ

def avnPack (R : AvnRow) : AurRow := (R.1,R.2.1.toFinset,R.2.2)

def avnSubs : List ℕ → List (List ℕ)
  | [] => [[]]
  | q::l => let sub := avnSubs l
            sub ++ sub.map (List.cons q)

theorem avn_subs (small : A⊆xs.toFinset) : ∃ ys∈avnSubs xs,ys.toFinset=A := by
  induction xs generalizing A with
  | nil =>
    have eq : A=∅ := by simpa using small
    exact ⟨[],by simp [avnSubs],eq.symm⟩
  | cons q l ih =>
    rw [List.toFinset_cons] at small
    have rest : A.erase q⊆l.toFinset := by
      intro s sm
      obtain ⟨ne,m⟩ := mem_erase.mp sm
      exact (mem_insert.mp (small m)).resolve_left ne
    obtain ⟨ys,m,eq⟩ := ih rest
    rw [avnSubs]
    by_cases qm : q∈A
    · refine ⟨q::ys,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨ys,m,rfl⟩)),?_⟩
      rw [List.toFinset_cons,eq,insert_erase qm]
    exact ⟨ys,List.mem_append.mpr (.inl m),eq.trans (erase_eq_of_notMem qm)⟩

def avnUpdate (xs ys : List ℕ) : List ℕ :=
  (xs.filter fun q => decide (¬q∣shiftProduct ys.toFinset)) ++ ys

theorem avn_update (xs ys : List ℕ) :
    (avnUpdate xs ys).toFinset =
      (xs.toFinset \ aurSpent xs.toFinset ys.toFinset) ∪ ys.toFinset := by
  ext q
  simp only [avnUpdate,aurSpent,List.mem_toFinset,List.mem_append,List.mem_filter,
    decide_eq_true_iff,mem_union,mem_sdiff,mem_filter]
  by_cases m : q∈xs <;> simp [m]

def AvnListCheck (b : ℕ) (R : AvnRow) (next : AvnRow → Bool) : Prop :=
  let z := R.1
  let xs := R.2.1
  let A := xs.toFinset
  let k := R.2.2
  AvnClear b z xs ∧
  ∀ ys∈avnSubs (avnOptions b xs),
    let X := ys.toFinset
    let J := aurSpent A X
    let a := aurAdded A X
    let B := avnUpdate xs ys
    shiftProduct X=2^a*(∏ q∈J,q) → AurKeep (b+1) z B.toFinset (k+a) → next (z,B,k+a)=true

instance avnListDec (b : ℕ) (R : AvnRow) (next : AvnRow → Bool) :
    Decidable (AvnListCheck b R next) := by
  unfold AvnListCheck
  dsimp only
  infer_instance

def avnListTree : ℕ → ℕ → AvnRow → Bool
  | 0, _, _ => false
  | f+1, b, R => decide (AvnListCheck b R (avnListTree f (b+1)))

theorem avn_list_child (C : AurContext p S T r z w d)
    (st : AurState T r w d b xs.toFinset k)
    {next : AvnRow → Bool} (good : AvnListCheck b (z,xs,k) next) :
    ∃ ys k', next (z,ys,k')=true ∧ AurState T r w d (b+1) ys.toFinset k' := by
  have pos : ∀ q∈xs.toFinset,0<q := fun q m => (st.spec q m).1.pos
  rcases aur_step C st with ⟨L,sub,eq,lo,hi⟩|⟨X,J,a,sub,price,opts,state,keep⟩
  · have block := avn_clear pos good.1 L (mem_powerset.mpr sub)
    change 2^b≤4*z*(∏ q∈L,q)-1 → 4*z*(∏ q∈L,q)-1<2^(b+1) →
      ¬AurPossible (4*z*(∏ q∈L,q)-1) at block
    rw [←eq,Nat.add_sub_cancel] at block
    exact (block lo hi (aur_possible C)).elim
  obtain ⟨rfl,rfl⟩ := aur_unique st sub price
  have small : X⊆aurOptions b xs.toFinset := fun _ h => aur_options C st (opts _ h).1 (opts _ h).2
  obtain ⟨ys,m,rfl⟩ := avn_subs (small.trans (avn_options b pos))
  rw [←avn_update xs ys] at state keep
  exact ⟨_,_,good.2 ys m price keep,state⟩

theorem avn_list_live (C : AurContext p S T r z w d)
    (st : AurState T r w d b xs.toFinset k)
    (fuel : ℕ) : avnListTree fuel b (z,xs,k)≠true := by
  induction fuel generalizing b xs k with
  | zero => simp [avnListTree]
  | succ f ih =>
    intro yes
    rw [avnListTree] at yes
    obtain ⟨ys,k',checked,st'⟩ := avn_list_child C st (of_decide_eq_true yes)
    exact ih st' checked

theorem avn_list_finish (rows : List AvnRow)
    (cover : aurRows7⊆(rows.map avnPack).toFinset)
    (checks : ∀ R∈rows,avnListTree 30 7 R=true) : AurReach 37 ∅ := by
  intro p S T m cost
  obtain ⟨r,z,w,d,A,k,C,h,st⟩ := aur_seven m cost
  obtain ⟨⟨z',xs,k'⟩,hit,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (cover h))
  simp only [avnPack,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact (avn_list_live C st 30 (checks _ hit)).elim

#print axioms avn_subs
#print axioms avn_update
#print axioms avn_list_child
#print axioms avn_list_live
#print axioms avn_list_finish

end FiveSeedForest
