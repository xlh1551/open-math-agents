import AvenaTree

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_prune {fuel : ℕ} {rows left : Finset AurRow} (reach : AurReach b rows)
    (cover : ∀ R∈rows,R∈left ∨ avnTree fuel b R=true) : AurReach b left := by
  intro p S T m cost
  obtain ⟨r,z,w,d,A,k,C,h,st⟩ := reach m cost
  exact ⟨r,z,w,d,A,k,C,(cover _ h).resolve_right (avn_live C st fuel),st⟩

theorem avn_subset {skip rows left : Finset AurRow} {fuel : ℕ}
    (reach : AurReach b rows)
    (cover : ∀ R∈rows,R∈left ∨ R∈skip)
    (checks : ∀ R∈skip,avnTree fuel b R=true) : AurReach b left :=
  avn_prune (fuel:=fuel) reach (fun R h => (cover R h).imp_right (checks R))

-- Each input row can be checked independently, with a different depth.
def AvnDead (b : ℕ) (R : AurRow) : Prop :=
  ∀ {p : ℕ} {S T : Finset ℕ} {r w d : ℕ}, AurContext p S T r R.1 w d →
    AurState T r w d b R.2.1 R.2.2 → False

theorem avn_leaf {R : AurRow} {fuel : ℕ} (checked : avnTree fuel b R=true) : AvnDead b R := by
  intro p S T r w d C st
  exact avn_live C st fuel checked

theorem avn_branch {R : AurRow} {children : Finset AurRow} (checked : AurMove b R children)
    (rest : ∀ V∈children,AvnDead (b+1) V) : AvnDead b R := by
  intro p S T r w d C st
  obtain ⟨A',k',mem,st'⟩ := aur_move C st checked
  exact rest _ mem C st'

theorem avn_drop {rows left : Finset AurRow} (reach : AurReach b rows)
    (cover : ∀ R∈rows,R∈left ∨ AvnDead b R) : AurReach b left := by
  intro p S T m cost
  obtain ⟨r,z,w,d,A,k,C,h,st⟩ := reach m cost
  exact ⟨r,z,w,d,A,k,C,(cover _ h).resolve_right (fun bad => bad C st),st⟩

theorem avn_take {R : AurRow} {rows : Finset AurRow} {P : AurRow → Prop}
    (head : P R) (tail : ∀ x∈rows,P x) : ∀ x∈insert R rows,P x :=
  (forall_mem_insert R rows P).mpr ⟨head,tail⟩

theorem avn_last {R : AurRow} {P : AurRow → Prop} (head : P R) :
    ∀ x∈({R} : Finset AurRow),P x := by
  intro x h
  exact (mem_singleton.mp h).symm ▸ head

#print axioms avn_prune
#print axioms avn_subset
#print axioms avn_leaf
#print axioms avn_branch
#print axioms avn_drop
#print axioms avn_take
#print axioms avn_last

end FiveSeedForest
