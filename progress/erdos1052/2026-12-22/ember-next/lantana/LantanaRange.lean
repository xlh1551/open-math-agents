import LantanaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lantana_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) :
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
    rcases lt_or_ge 1 r with proper|small
    · exact ok (lantana_data D free pp fac proper win)
    have res : e%6=1 := D.residue
    have ne : r≠0 := by
      intro eq
      have ez : e=0 := by show padicValNat 2 n=0;rw [fac,eq,mul_zero]
      omega
    have ep : padicValNat 2 n=p := by rw [fac,show r=1 by omega,mul_one]
    obtain ⟨side,bd,_⟩ := (jade_prime D free (by rwa [ep])).resolve_left ok
    have ud : u=padicValNat 2 n-2*bayWidth d := by unfold u e j elmDistance;omega
    rw [show r=1 by omega,pow_succ,ud] at win
    have := pp.pos
    omega
  exact Or.inr ⟨strict,jade_log (k:=2) pp.pos (by omega)⟩

theorem lantana_log {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    elmDistance e (2*j)+r≤Nat.log 2 p+2 → 4*h+Nat.log 2 e≤e+15 := by
  intro e j h hr
  by_contra bad
  exact (Nat.not_lt_of_ge hr) ((lantana_range D free pp fac).resolve_left bad).2

#print axioms lantana_range
#print axioms lantana_log

end FiveSeedForest
