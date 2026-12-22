import GardeniaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem gardenia_range (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let s := Nat.log 2 e
    let u := elmDistance e (2*j)
    (e<65536 ∨ e≤104*u ∨ (2*e-u)*(s-12)≤u^2 ∨
      (e<524288 ∧ (e≤2*j ∨ h%12≠5 ∨ e+1≠4*h))) → 4*h+s≤e+15 := by
  intro e j h s u hit
  by_contra fail
  obtain ⟨large,near,_,lim,_,_,_,_,eq,edge⟩ := (gardenia_data D free).resolve_left fail
  have last : e<524288 ∧ (e≤2*j ∨ h%12≠5 ∨ e+1≠4*h) := by
    rcases hit with small|far|big|last
    · exact (small.not_ge large).elim
    · exact (near.not_ge far).elim
    · exact (lim.not_ge big).elim
    exact last
  have lt : s<19 := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by exact (show 0<e from lt_of_lt_of_le (by decide) large).ne')).mpr last.1
  have he : e+1=4*h := eq (by exact Nat.le_of_lt_succ lt)
  have hs : 2*j<e ∧ h%12=5 := ⟨(edge he).1,(edge he).2.1⟩
  omega

#print axioms gardenia_range

end FiveSeedForest
