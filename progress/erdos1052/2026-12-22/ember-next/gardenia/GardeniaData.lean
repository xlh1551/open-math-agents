import GardeniaTight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem gardenia_bound (D : Data n S) (free : CamelliaFree n S d)
    (lo : 2*bayWidth d≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let h := bayHeight d
    let u := e-2*bayWidth d
    u^2+(2*e-u)*(4*h)<(2*e-u)*(e+4) := by
  intro e h u
  obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have dv : F.value∣2^e+1 := by rw [val];exact free.2.1
  rw [w] at lo
  have main := gardenia_narrow F mm least prime odd dv lo
  dsimp only at main
  rw [←cost,←w,show elmDistance e (2*bayWidth d)=u by unfold u elmDistance;omega] at main
  have ht : 4*h≤e+1 := fern_candidate D free
  have link := Nat.sub_add_cancel (by omega : 4*h≤e+4)
  exact (Nat.add_lt_add_right main ((2*e-u)*(4*h))).trans_eq (by rw [←mul_add,link])

theorem gardenia_data (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let s := Nat.log 2 e
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    4*h+s≤e+15 ∨
     (65536≤e ∧ 104*u<e ∧ u^2<(2*e-u)*g ∧ u^2<(2*e-u)*(s-12) ∧
      3≤g ∧ g≤s-12 ∧ g%3≠2 ∧ (e<2*j → u≤g+2) ∧
      (s≤18 → e+1=4*h) ∧
      (e+1=4*h → 2*j<e ∧ h%12=5 ∧ (2*2^h-3).Prime ∧ (4*2^h-7).Prime)) := by
  intro e j h s u g
  by_cases ok : 4*h+s≤e+15
  · exact Or.inl ok
  obtain ⟨_,_,width,lim,wide,low,cap,res,eq⟩ := (gardenia_candidate D free).resolve_left ok
  have edge := gardenia_equality D free (Nat.lt_of_not_ge ok)
  have large : 65536≤e := by
    by_cases early : s≤18
    · exact (edge (eq early)).2.2.2.2
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤s)
    exact this.trans (Nat.pow_log_le_self 2 (by have := D.residue;unfold e;omega))
  have tight : 104*u<e := gardenia_tight large width cap (by
    intro early
    have he : e+1=4*h := eq early
    change e+4-4*h=3
    omega)
  right
  refine ⟨large,tight,width,lim,low,cap,res,wide,eq,?_⟩
  intro ht
  obtain ⟨side,phase,p1,p2,_⟩ := edge ht
  exact ⟨side,phase,p1,p2⟩

#print axioms gardenia_bound
#print axioms gardenia_data

end FiveSeedForest
