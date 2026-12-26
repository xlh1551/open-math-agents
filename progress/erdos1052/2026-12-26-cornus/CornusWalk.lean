import CornusLine
import CornusMod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def crnClosed : ℕ → ℕ → ℕ → Bool
  | 0,i,b => !crnOK i b
  | n+1,i,b => !crnOK i b ||
    (crnClosed n (i+1) (2*b) && crnClosed n (i+1) (2*b+1))

theorem crn_now : ∀ r : Fin 12, crnOK (r.val+1) 1=true → r.val=4 := by
  decide +kernel

theorem crn_closed : crnClosed 6 5 1=true := by decide +kernel

theorem crn_blocked {F : ℕ → ℕ}
    (child : ∀ j, j+1≤l → F (j+1)=2*F j ∨ F (j+1)=2*F j+1)
    (test : ∀ j, j≤l → crnOK (s+j) (F j)=true)
    (n : ℕ) (room : i+n≤l) (phase : (s+i)%12=r%12)
    (hit : crnClosed n r (F i)=true) : False := by
  have good : ∀ i r : ℕ, i≤l → (s+i)%12=r%12 → crnOK r (F i)=true := by
    intro j z le eq
    have ok := test j le
    unfold crnOK at ok ⊢
    rwa [eq] at ok
  induction n generalizing i r with
  | zero =>
    have ok := good i r (by omega) phase
    rw [crnClosed,ok] at hit
    contradiction
  | succ n ih =>
    have ok := good i r (by omega) phase
    rw [crnClosed,ok,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hit
    have more : i+1+n≤l := by omega
    have next : (s+(i+1))%12=(r+1)%12 := by omega
    apply ih more next
    rcases child i (by omega) with eq|eq
    · rw [eq];exact hit.1
    rw [eq];exact hit.2

theorem crn_word {F : ℕ → ℕ} (init : F 0=0)
    (child : ∀ j, j+1≤l → F (j+1)=2*F j ∨ F (j+1)=2*F j+1)
    (test : ∀ j, j≤l → crnOK (s+j) (F j)=true)
    (cap : i≤l) (fit : ∀ j, j < i → (s+j)%12=4 → j+7≤l) :
    F i=0 := by
  induction i with
  | zero => exact init
  | succ i ih =>
    have prev := ih (by omega) (fun j lt => fit j (by omega))
    have step := child i cap
    have hit := test (i+1) cap
    by_contra! miss
    have one : F (i+1)=1 := by omega
    rw [one,←Nat.add_assoc] at hit
    have ph : (s+i)%12=4 := by
      apply crn_now ⟨(s+i)%12,by omega⟩
      dsimp only
      unfold crnOK at hit ⊢
      rwa [show ((s+i)%12+1)%12=(s+i+1)%12 by omega]
    have room := fit i (by omega) ph
    apply crn_blocked child test (i:=i+1) (r:=5) 6 (by omega) (by omega)
    rw [one]
    exact crn_closed

theorem crn_ones (R : BtlRun e d u g m t f x q a) (ip : i≤a+1) (deep : a+1+i≤m) :
    crnB d a i=0 := by
  have tp := R.tp
  have lb := R.lb
  have rm := R.room
  have dv := (btl_phase R).2.1
  let l := min (a+1) (m-(a+1))
  have init : crnB d a 0=0 := by simp [crnB]
  apply crn_word (F:=crnB d a) (s:=0) (l:=l) init
  · intro j hj
    exact crn_child R (by unfold l at hj;omega)
  · intro j hj
    have more : a+1+j≤m := by unfold l at hj;omega
    obtain ⟨top,low,_⟩ := crn_repr R (by unfold l at hj;omega) more
    rw [zero_add]
    exact crn_ok R more top low
  · unfold l;omega
  intro j lt ph
  unfold l
  omega

#print axioms crn_now
#print axioms crn_closed
#print axioms crn_blocked
#print axioms crn_word
#print axioms crn_ones

end FiveSeedForest
