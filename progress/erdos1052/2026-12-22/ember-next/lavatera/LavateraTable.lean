import LavateraNode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def lavAll (t w : ℕ) : Bool :=
  (List.range 60).all fun E =>
    if E%6=1 ∧ E%4=w then lavWalk t E 27 0 0 0 else true

theorem lav_three : lavAll 3 3=true := by decide +kernel
theorem lav_seven : lavAll 7 3=true := by decide +kernel
theorem lav_eight : lavAll 8 1=true := by decide +kernel
theorem lav_eleven : lavAll 11 3=true := by decide +kernel
theorem lav_twelve : lavAll 12 1=true := by decide +kernel

theorem lav_no (H : DorRun e d u g m t f x q a) : False := by
  have odd : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := H.bad
    exact D.residue
  have cases := yus_cases H.bad H.main
  have no : ¬(t=12 ∧ e%4=3 ∨ t=13 ∧ e%4=1) := fun c => bor_no H.bad H.main c
  have sm := H.small
  have check : lavAll t (e%4)=true := by
    have rows : t=3 ∧ e%4=3 ∨ t=7 ∧ e%4=3 ∨ t=8 ∧ e%4=1 ∨
        t=11 ∧ e%4=3 ∨ t=12 ∧ e%4=1 := by omega
    rcases rows with ⟨ht,hw⟩|⟨ht,hw⟩|⟨ht,hw⟩|⟨ht,hw⟩|⟨ht,hw⟩ <;> rw [ht,hw]
    · exact lav_three
    · exact lav_seven
    · exact lav_eight
    · exact lav_eleven
    exact lav_twelve
  rw [lavAll,List.all_eq_true] at check
  have out := check (e%60) (List.mem_range.mpr (by omega))
  rw [if_pos (by omega : e%60%6=1 ∧ e%60%4=e%4)] at out
  apply lav_reach (i:=0) (s:=27) H (by decide)
  simpa only [pow_zero,Nat.mod_one] using out

open FiveNoFive FiveSuccessorCatalog

theorem lav_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    4*bayHeight d+2*bayWidth d+24≤2*padicValNat 2 n := by
  by_contra! gap
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  obtain ⟨a,run⟩ := heb_from fail H (by omega)
  exact lav_no run

#print axioms lav_three
#print axioms lav_seven
#print axioms lav_eight
#print axioms lav_eleven
#print axioms lav_twelve
#print axioms lav_no
#print axioms lav_width

end FiveSeedForest
