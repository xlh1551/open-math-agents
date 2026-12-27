import AuriniaStep
import AuriniaRoot

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

abbrev AurRow := ℕ × Finset ℕ × ℕ

def aurInitial : Finset AurRow := aurStarts.image fun u => (u.1,{u.2.1},u.2.2)

def aurOrdinary (b : ℕ) (L : Finset ℕ) : ℕ :=
  let n := ∏ q∈L,q
  2^Nat.log2 (2^(b+1)/n)*n-1

def aurOptions (b : ℕ) (A : Finset ℕ) :=
  (A.powerset.filter fun L =>
    (∏ s∈L,s)≤2^(b+1) ∧
    let q := aurOrdinary b L
    2^b≤q ∧ q<2^(b+1) ∧ q∉A ∧ AurEligible q).image (aurOrdinary b)

def AurBlocked (b z : ℕ) (A : Finset ℕ) : Prop :=
  ∀ L∈A.powerset,
    let r := 4*z*(∏ q∈L,q)-1
    2^b≤r → r<2^(b+1) → ¬AurPossible r

instance aurBlockedDec (b z : ℕ) (A : Finset ℕ) : Decidable (AurBlocked b z A) := by
  unfold AurBlocked
  infer_instance

def AurMove (b : ℕ) (R : AurRow) (next : Finset AurRow) : Prop :=
  let z := R.1
  let A := R.2.1
  let k := R.2.2
  AurBlocked b z A ∧
  ∀ X∈(aurOptions b A).powerset,
    let J := aurSpent A X
    let a := aurAdded A X
    let B := (A \ J) ∪ X
    shiftProduct X=2^a*(∏ q∈J,q) → AurKeep (b+1) z B (k+a) → (z,B,k+a)∈next

instance aurMoveDec (b : ℕ) (R : AurRow) (next : Finset AurRow) :
    Decidable (AurMove b R next) := by
  unfold AurMove
  dsimp only
  infer_instance

variable {r z w d k q : ℕ} {A : Finset ℕ}

theorem aur_options (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    (qm : q∈T) (opt : AurOption b A q) : q∈aurOptions b A := by
  obtain ⟨_,_,_,_,lo,hi,i,L,sub,eq⟩ := opt
  have out : q∉aubSmall T b := fun h => (mem_filter.mp h).2.not_ge (by omega)
  have pos : 0<∏ x∈L,x := prod_pos fun x xm => (st.spec _ (sub xm)).1.pos
  have value : aurOrdinary b L=q := by
    unfold aurOrdinary
    dsimp only
    rw [Nat.log2_eq_log_two,←aur_power pos lo hi eq,←eq,Nat.add_sub_cancel]
  have sz := (Nat.le_of_dvd (Nat.succ_pos q)
    (show (∏ x∈L,x)∣q+1 by rw [eq];exact dvd_mul_left _ _)).trans hi
  refine mem_image.mpr ⟨L,mem_filter.mpr ⟨mem_powerset.mpr sub,sz,?_⟩,value⟩
  dsimp only
  rw [value]
  exact ⟨by omega,by omega,aur_out C st qm out,aur_eligible C.cand qm⟩

theorem aur_move (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    {next : Finset AurRow} (good : AurMove b (z,A,k) next) :
    ∃ A' k', (z,A',k')∈next ∧ AurState T r w d (b+1) A' k' := by
  rcases aur_step C st with ⟨L,sub,eq,lo,hi⟩|⟨X,J,a,sub,price,opts,state,keep⟩
  · have block := good.1 L (mem_powerset.mpr sub)
    change 2^b≤4*z*(∏ q∈L,q)-1 → 4*z*(∏ q∈L,q)-1<2^(b+1) →
      ¬AurPossible (4*z*(∏ q∈L,q)-1) at block
    rw [←eq,Nat.add_sub_cancel] at block
    exact (block lo hi (aur_possible C)).elim
  obtain ⟨rfl,rfl⟩ := aur_unique st sub price
  have small : X⊆aurOptions b A := fun _ h => aur_options C st (opts _ h).1 (opts _ h).2
  exact ⟨_,_,good.2 X (mem_powerset.mpr small) price keep,state⟩

#print axioms aur_options
#print axioms aur_move

end FiveSeedForest
