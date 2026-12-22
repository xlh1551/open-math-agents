import IrisTight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem iris_candidate {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    4*h+Nat.log 2 e≤e+15 ∨
      (65536≤e ∧ 146*u<e ∧ 2*u^2<(3*e+u)*g ∧ g≤Nat.log 2 e-12 ∧
       (524288≤e → 223*u<e) ∧ (e<524288 → e+1=4*h) ∧
       (e+1=4*h → 2*j<e ∧ u^2+6*(j%u)≤3*e+9*u ∧
        (h%60=41 ∨ h%60=53) ∧ (e%240=163 ∨ e%240=211))) := by
  intro e j h u g
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨large,near,_,early,edge⟩ := (hibiscus_candidate D free).resolve_left ok
  obtain ⟨_,_,_,_,low,cap,_,upper,_⟩ := (gardenia_data D free).resolve_left ok
  have bound : 2*u^2<(3*e+u)*g := by
    rcases le_or_gt (2*j) e with lo|hi
    · exact iris_bound D free lo
    exact iris_upper near low (upper hi)
  have late := fun h : 524288≤e => iris_late h bound cap
  have eqbd (eq : e+1=4*h) : u^2+6*(j%u)≤3*e+9*u := by
    obtain ⟨_,_,_,_,bd⟩ := iris_equality D free (Nat.lt_of_not_ge ok) eq
    exact bd
  right
  refine ⟨large,?_,bound,cap,late,early,?_⟩
  · rcases lt_or_ge e 524288 with lt|ge
    · have := eqbd (early lt)
      exact iris_early large (by omega)
    have := late ge
    omega
  intro eq
  exact ⟨(edge eq).1,eqbd eq,(edge eq).2⟩

#print axioms iris_candidate

end FiveSeedForest
