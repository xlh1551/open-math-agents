import HibiscusEquality

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem hibiscus_candidate {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    4*h+Nat.log 2 e≤e+15 ∨
      (65536≤e ∧ 104*u<e ∧ u^2<(2*e-u)*(Nat.log 2 e-12) ∧
       (e<524288 → e+1=4*h) ∧
       (e+1=4*h → 2*j<e ∧ (h%60=41 ∨ h%60=53) ∧ (e%240=163 ∨ e%240=211))) := by
  intro e j h u
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨large,near,_,lim,_,_,_,_,early,edge⟩ := (gardenia_data D free).resolve_left ok
  have low : 65536≤e := large
  have res : e%6=1 := D.residue
  have five : ¬5∣e := no_five_index D
  have hp : Nat.Prime h := (camellia_leaf D free).2.1
  right
  refine ⟨large,near,lim,?_,?_⟩
  · intro small
    have lt : Nat.log 2 e<19 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : e≠0)).mpr small
    exact early (Nat.le_of_lt_succ lt)
  intro eq
  obtain ⟨side,h12,p1,p2⟩ := edge eq
  have md : h%12=5 := h12
  have := hibiscus_residue (by omega : 3≤h) (Nat.odd_iff.mpr (by omega)) hp p1 p2
  exact ⟨side,by omega,by omega⟩

#print axioms hibiscus_candidate

end FiveSeedForest
