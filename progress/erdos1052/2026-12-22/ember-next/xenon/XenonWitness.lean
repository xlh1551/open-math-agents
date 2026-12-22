import XenonSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

structure XenonWitness (e d j h u q k : ℕ) : Prop where
  lower : PeonyLower e d j h u q
  path : WattlePath d
  dv : 120*e∣d-1
  far : 13≤u
  eq : XenonEq e u q k
  exactK : k%120=xenonK e u
  bound : 16*(e*k)≤17*2^u
  gain : e+1≠4*h → e*k<2^u

theorem xenon_witness {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    4*h+Nat.log 2 e≤e+15 ∨
      (2*j<e ∧ ∃ q k, XenonWitness e d j h u q k) := by
  intro e j h u
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,path,dv⟩ := (camellia_residue D free).resolve_left ok
  obtain ⟨large,_,_,_,low,_,res,_⟩ := (gardenia_data D free).resolve_left ok
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  have bad : e+15<4*F.cost m+Nat.log 2 e := by rw [←ht];exact Nat.lt_of_not_ge ok
  obtain ⟨_,r,q,H,cap,old⟩ := peony_exception F mm least ep dvd bad
  rw [val,←w,←ht] at H
  have split : e=2*j+r := H.split
  have mod : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have eq : u=r := by unfold u;omega
  rw [eq]
  obtain ⟨k,sg,bound,gain⟩ := xenon_sign H ep odd large cap old dv (camellia_leaf D free).2.2 low res
  have key := xenon_exact H ep mod large cap old dv sg
  have far := (jade_scale large cap old).1
  exact Or.inr ⟨by omega,q,k,H,path,dv,far,sg,key,bound,gain⟩

#print axioms xenon_witness

end FiveSeedForest
