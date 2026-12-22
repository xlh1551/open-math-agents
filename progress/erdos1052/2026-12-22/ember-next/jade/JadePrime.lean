import JadeBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jade_prime {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    4*h+Nat.log 2 e≤e+15 ∨
      (2*j<e ∧ 96*e≤17*2^u ∧ (e+1≠4*h → 6*e<2^u) ∧
       (e%8=1 → 90*e<2^u) ∧ (e%8=5 → 10*e<2^u) ∧ (e%8=7 → 14*e<2^u)) := by
  intro e j h u
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left ok
  obtain ⟨large,_,_,_,low,_,res,_⟩ := (gardenia_data D free).resolve_left ok
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  have bad : e+15<4*F.cost m+Nat.log 2 e := by rw [←ht];exact Nat.lt_of_not_ge ok
  obtain ⟨_,r,q,H,cap,old⟩ := peony_exception F mm least ep dvd bad
  rw [val,←w,←ht] at H
  have split : e=2*j+r := H.split
  have odd : Odd e := ep.odd_of_ne_two (by have : 65536≤e := large;change e≠2;omega)
  have := Nat.odd_iff.mp odd
  have eq : u=r := by unfold u;omega
  rw [eq]
  exact Or.inr ⟨by omega,jade_bound H ep odd large cap old dv (camellia_leaf D free).2.2 low res⟩

theorem jade_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let s := Nat.log 2 e
    (e≤2*j+s+2 ∨ (e%8≠3 ∧ e≤2*j+s+3) ∨ (e%8=1 ∧ e≤2*j+s+6)) →
      4*h+s≤e+15 := by
  intro e j h s hit
  by_contra bad
  obtain ⟨side,main,_,one,five,seven⟩ := (jade_prime D free ep).resolve_left bad
  have pos : 0<e := ep.pos
  have odd : Odd e := ep.odd_of_ne_two (by have := ((iris_candidate D free).resolve_left bad).1;omega)
  have := Nat.odd_iff.mp odd
  have base := jade_log (u:=padicValNat 2 n-2*bayWidth d) (k:=2) pos (by omega)
  by_cases c : e%8=1
  · have b := one c
    have := jade_log (u:=padicValNat 2 n-2*bayWidth d) (k:=6) pos (by omega)
    omega
  have hi : e%8=5 ∨ e%8=7 := by omega
  have := jade_log (u:=padicValNat 2 n-2*bayWidth d) (k:=3) pos (by
    rcases hi with r|r
    · have := five r;omega
    have := seven r;omega)
  omega

#print axioms jade_prime
#print axioms jade_range

end FiveSeedForest
