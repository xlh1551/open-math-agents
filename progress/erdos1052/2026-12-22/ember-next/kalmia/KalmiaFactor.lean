import KalmiaExact

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kalmia_factor (res : e%6=1) (five : ¬5∣e) (fac : e=p*r) (proper : 1<r) :
    7≤r := by
  have od : Odd e := Nat.odd_iff.mpr (by omega)
  have orr := Nat.odd_iff.mp (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ od)).2
  have ne3 : r≠3 := by
    intro eq
    rw [eq] at fac;omega
  have ne5 : r≠5 := by
    intro eq
    rw [eq] at fac;omega
  omega

theorem kalmia_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (proper : 1<r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    2^(u+r)≤7*p →
    4*h+Nat.log 2 e≤e+15 ∨
      (∃ q C, KalmiaSide e d j h u q C ∧ KalmiaExact p r u q C) := by
  intro e j h u win
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have rr := kalmia_factor res (no_five_index D) fac proper
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left ok
  have large : 65536≤e := ((iris_candidate D free).resolve_left ok).1
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  rw [val,←w,←ht] at H
  have ur : 1≤u := by unfold u elmDistance;omega
  exact Or.inr ⟨q,C,H,kalmia_exact H odd (by omega) (Nat.lt_of_not_ge ok)
    dv pp fac rr ur win⟩

#print axioms kalmia_factor
#print axioms kalmia_data

end FiveSeedForest
