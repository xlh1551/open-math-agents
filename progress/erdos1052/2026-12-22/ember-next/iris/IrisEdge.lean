import IrisLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_edge (F : NettleForest) (mm : m∈F.nodes) (least : ∀x∈F.nodes,m≤x)
    (prime : ∀x∈F.nodes,Nat.Prime x) (odd : Odd e) (dvd : F.value∣2^e+1)
    (split : e=2*F.width+u) (edge : e+1=4*F.cost m)
    (large : 12≤F.cost m) (gap : F.cost m+6≤F.width) (uj : u≤F.width)
    (phase : F.cost m%12=5) :
    ∃q, PeonyLower e F.value F.width (F.cost m) u q ∧
      4*q^2≤25*2^u ∧ u^2+6*(F.width%u)≤3*e+9*u := by
  have single : ∀p∈F.leaves,p=m := by
    intro p pm
    by_contra ne
    have := fern_width F mm least pm ne
    omega
  have legal := wattle_ivy (wattle_path F prime mm single (nettle_value_large F mm least) odd dvd)
  have tight := iris_prefix F mm least single prime odd dvd (by omega) phase
  obtain ⟨q,H⟩ := peony_lower F mm least dvd split
  exact ⟨q,H,iris_lower H odd legal edge large gap uj tight⟩

open FiveNoFive FiveSuccessorCatalog

theorem iris_equality {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (edge : padicValNat 2 n+1=4*bayHeight d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    2*j<e ∧ ∃q, PeonyLower e d j h u q ∧
      4*q^2≤25*2^u ∧ u^2+6*(j%u)≤3*e+9*u := by
  intro e j h u
  obtain ⟨big,near,_,_,eq⟩ := (hibiscus_candidate D free).resolve_left (Nat.not_le.mpr bad)
  obtain ⟨side,ph,_⟩ := eq edge
  obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have dv : F.value∣2^e+1 := by rw [val];exact free.2.1
  have form : e=2*F.width+u := by unfold u j e elmDistance;omega
  have ht : e+1=4*F.cost m := by rw [←cost];exact edge
  have b : 65536≤e := big
  have nu : 104*u<e := near
  have phase : F.cost m%12=5 := by omega
  refine ⟨side,?_⟩
  have ans := iris_edge F mm least prime odd dv form ht (by omega) (by omega) (by omega) phase
  rw [val,←w,←cost] at ans
  exact ans

#print axioms iris_edge
#print axioms iris_equality

end FiveSeedForest
