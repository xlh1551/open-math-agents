import Paeonia53Filter

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n L j u v : ℕ} {S Y : Finset ℕ} {b : Bool} {J : List ℕ} {more : ℕ → Bool}

/-- At fuel zero only the direct cuts and empty intervals can close
a state. Positive fuel pays for one more least-prime step. -/
def paeRun (b : Bool) (more : ℕ → Bool) : ℕ → OrrSearch
  | 0 => fun L j u v _ => orrRun (fun _ _ _ => false) L j u v
  | f+1 => fun L j u v J => orrRun (paeVisit b more (paeRun b more f) j u v J) L j u v

theorem pae_sound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (pass : paePass more) (f : ℕ) (big : 373 < L)
    (state : orrState n S b Y L j u v J.toFinset)
    (test : paeRun b more f L j u v J = true) : False := by
  induction f generalizing Y L j u v J with
  | zero =>
    rw [paeRun] at test
    obtain ⟨_,_,_,_,_,_,_,bad⟩ := orr_complete D large shape ha hb state test
    exact Bool.false_ne_true bad
  | succ f ih =>
    rw [paeRun] at test
    obtain ⟨lo,top,c,p,le,room,step,visit⟩ := orr_complete D large shape ha hb state test
    have next := orr_next D state step room
    have tested := pae_visit D large shape ha hb pass (big.trans_le le) step visit
    have up : 373 < p+1 := (big.trans_le (le.trans step.2.2.1)).trans (Nat.lt_succ_self p)
    exact ih up next tested

def paeCheck (more : ℕ → Bool) (f : ℕ) (b : Bool) (h : ChvVector) (M : List (List ℕ)) : Bool :=
  nglCheck (olvWrap b h (paeRun b more f 22000)) b h M

def paePlain : ℕ → Bool := fun _ => true

theorem pae_plain : paePass paePlain := fun _ _ _ => rfl

theorem pae_reject (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) (pass : paePass more) (f : ℕ) :
    ¬olvReached (paeRun b more f 22000) b n S 22000 := by
  rintro ⟨j,u,v,J,r,rep,tail,test⟩
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  exact pae_sound D large shape ha hb pass f (by decide : 373 < 22000) ⟨r,tail,rep⟩ test

#print axioms pae_sound
#print axioms pae_plain
#print axioms pae_reject

end FiveSeedForest
