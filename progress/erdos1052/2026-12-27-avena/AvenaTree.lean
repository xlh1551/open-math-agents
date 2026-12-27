import AuriniaComplete

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p r z w d k b : ℕ} {S T A : Finset ℕ}

-- The callback only runs on surviving successors. The power and subset
-- extraction are deterministic even though a row may have many successors.
def AvnCheck (b : ℕ) (R : AurRow) (next : AurRow → Bool) : Prop :=
  let z := R.1
  let A := R.2.1
  let k := R.2.2
  AurBlocked b z A ∧
  ∀ X∈(aurOptions b A).powerset,
    let J := aurSpent A X
    let a := aurAdded A X
    let B := (A \ J) ∪ X
    shiftProduct X=2^a*(∏ q∈J,q) → AurKeep (b+1) z B (k+a) → next (z,B,k+a)=true

instance avnCheckDec (b : ℕ) (R : AurRow) (next : AurRow → Bool) :
    Decidable (AvnCheck b R next) := by
  unfold AvnCheck
  dsimp only
  infer_instance

-- Zero fuel cannot certify a branch.
def avnTree : ℕ → ℕ → AurRow → Bool
  | 0, _, _ => false
  | f+1, b, R => decide (AvnCheck b R (avnTree f (b+1)))

theorem avn_child (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    {next : AurRow → Bool} (good : AvnCheck b (z,A,k) next) :
    ∃ A' k', next (z,A',k')=true ∧ AurState T r w d (b+1) A' k' := by
  rcases aur_step C st with ⟨L,sub,eq,lo,hi⟩|⟨X,J,a,sub,price,opts,state,keep⟩
  · have block := good.1 L (mem_powerset.mpr sub)
    change 2^b≤4*z*(∏ q∈L,q)-1 → 4*z*(∏ q∈L,q)-1<2^(b+1) →
      ¬AurPossible (4*z*(∏ q∈L,q)-1) at block
    rw [←eq,Nat.add_sub_cancel] at block
    exact (block lo hi (aur_possible C)).elim
  obtain ⟨rfl,rfl⟩ := aur_unique st sub price
  have small : X⊆aurOptions b A := fun _ h => aur_options C st (opts _ h).1 (opts _ h).2
  exact ⟨_,_,good.2 X (mem_powerset.mpr small) price keep,state⟩

theorem avn_live (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    (fuel : ℕ) : avnTree fuel b (z,A,k)≠true := by
  induction fuel generalizing b A k with
  | zero => simp [avnTree]
  | succ f ih =>
    intro yes
    rw [avnTree] at yes
    obtain ⟨A',k',checked,st'⟩ := avn_child C st (of_decide_eq_true yes)
    exact ih st' checked

theorem avn_close {rows : Finset AurRow} {fuel : ℕ} (reach : AurReach b rows)
    (checks : ∀ R∈rows,avnTree fuel b R=true) : AurReach (b+fuel) ∅ := by
  intro p S T m cost
  obtain ⟨r,z,w,d,A,k,C,h,st⟩ := reach m cost
  exact (avn_live C st fuel (checks _ h)).elim

theorem avn_finish (checks : ∀ R∈aurRows7,avnTree 30 7 R=true) : AurReach 37 ∅ :=
  avn_close aur_seven checks

#print axioms avn_child
#print axioms avn_live
#print axioms avn_close
#print axioms avn_finish

end FiveSeedForest
