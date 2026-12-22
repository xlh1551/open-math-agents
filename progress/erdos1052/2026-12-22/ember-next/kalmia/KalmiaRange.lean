import KalmiaFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kalmia_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (proper : 1<r)
    (cl : p%8=5 ∨ p%8=7) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    4*h+Nat.log 2 e≤e+15 ∨ (7*p<2^(u+r) ∧ Nat.log 2 p+3≤u+r) := by
  intro e j h u
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  have strict : 7*p<2^(u+r) := by
    by_contra! win
    obtain ⟨q,C,_,eq⟩ := (kalmia_data D free pp fac proper win).resolve_left ok
    rcases eq with ⟨res,_⟩|⟨res,_⟩ <;> omega
  exact Or.inr ⟨strict,jade_log (k:=2) pp.pos (by omega)⟩

theorem kalmia_log {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (proper : 1<r)
    (cl : p%8=5 ∨ p%8=7) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    elmDistance e (2*j)+r≤Nat.log 2 p+2 → 4*h+Nat.log 2 e≤e+15 := by
  intro e j h hr
  dsimp only [e,j] at hr
  by_contra bad
  have := ((kalmia_range D free pp fac proper cl).resolve_left bad).2
  omega

#print axioms kalmia_range
#print axioms kalmia_log

end FiveSeedForest
