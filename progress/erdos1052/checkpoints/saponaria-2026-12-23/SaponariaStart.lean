import SaponariaShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_zero (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (low : t≤k) (deep : k≤m)
    (line : jsnBottom q m k+pavC d (k-1)+1=3*2^(k-2)) :
    pavC d (k-1)%15=0 ∨ pavY d m k%15=0 := by
  have pow : 2∣2^(k-2) := dvd_pow_self 2 (by omega : k-2≠0)
  by_cases ev : jsnBottom q m k%2=0
  · exact Or.inr (spn_yeven H (by omega) low deep ev)
  exact Or.inl (spn_ceven bad H (by omega) (by omega) (by omega))

theorem spn_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (tp : 25≤t) (floor : t/2≤a) (cap : a≤t-1) :
    jsnBottom q m t+pavC d (t-1)+1=3*2^(t-2) ∧ spnPhase t e := by
  have off := H.offset
  have ou := H.ou
  have mt : t≤m := by omega
  have odd : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have pair := spn_pair bad H head (by omega : 2≤t) cap (by omega) mt
  have sh := spn_shift H tp
  let r := pavC d (t-1)+pavY d m t
  rcases pair with line|one
  · have z := spn_zero bad H tp le_rfl mt line
    have dig : endiveDigit (r%15)=true := by
      have cd := pav_digit bad H (show 2≤t-1 by omega) (by omega)
      have yd : endiveDigit (pavY d m t%15)=true := endive_digit H.band.legal _
      unfold r
      rcases z with cz|yz
      · rwa [show (pavC d (t-1)+pavY d m t)%15=pavY d m t%15 by omega]
      · rwa [show (pavC d (t-1)+pavY d m t)%15=pavC d (t-1)%15 by omega]
    exact ⟨line,(spn_cases (b:=0) tp odd dig (by unfold r;omega) (Or.inl rfl)).2⟩
  · obtain ⟨cz,yz⟩ := spn_double bad H head tp le_rfl cap mt (by omega) (by omega)
    have rz : r%15=0 := by unfold r;omega
    have dig : endiveDigit (r%15)=true := by rw [rz];decide
    have imp := (spn_cases (b:=1) tp odd dig (by unfold r;omega) (Or.inr ⟨rfl,rz⟩)).1
    contradiction

#print axioms spn_zero
#print axioms spn_start

end FiveSeedForest
