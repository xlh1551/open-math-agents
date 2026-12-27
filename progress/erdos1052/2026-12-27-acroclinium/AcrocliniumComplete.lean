import AcrocliniumHeight
import AcrocliniumExamples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_examples {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    let a := Nat.log 2 r
    ((r+2=3*p ∧ ((2*j≤e ∧ 3*((u+1)/2)+11≤a) ∨ 3*u+11≤a ∨
      (e<2*j ∧ 7≤u ∧ 3*u+2≤a))) ∨
     (r+2=5*p ∧ ((2*j≤e ∧ 5*((u+1)/2)+25≤a) ∨ 5*u+30≤a ∨
      (e<2*j ∧ 7≤u ∧ 5*u+15≤a)))) → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u a win
  have ou : u%2=1 := by
    have odd := H.residue
    unfold u e elmDistance
    omega
  have pos := pp.pos
  rcases win with ⟨gap,width⟩|⟨gap,width⟩
  · obtain ⟨c,test⟩ := acr_three rp.pos ou width
    have shift : r=3*(p-1)+1 := by omega
    exact acr_point (Z:=1) (k:=0) H free pp rp fac (by decide) (by decide)
      shift rfl (by decide) test
  obtain ⟨c,test⟩ := acr_five rp.pos ou width
  have shift : r=5*(p-1)+3 := by omega
  exact acr_point (Z:=1) (k:=1) H free pp rp fac (by decide) (by decide)
    shift rfl (by decide) test

theorem acr_widths {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    let a := Nat.log 2 r
    ((r+2=3*p ∧ 619≤a ∧ (u≤206 ∨ (2*j≤e ∧ u≤404))) ∨
     (r+2=5*p ∧ 628≤a ∧ (u≤122 ∨ (2*j≤e ∧ u≤240)))) →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u a win
  have ou : u%2=1 := by
    have odd := H.residue
    unfold u e elmDistance
    omega
  apply acr_examples H free pp rp fac
  change (r+2=3*p ∧ ((2*j≤e ∧ 3*((u+1)/2)+11≤a) ∨ 3*u+11≤a ∨
      (e<2*j ∧ 7≤u ∧ 3*u+2≤a))) ∨
    (r+2=5*p ∧ ((2*j≤e ∧ 5*((u+1)/2)+25≤a) ∨ 5*u+30≤a ∨
      (e<2*j ∧ 7≤u ∧ 5*u+15≤a)))
  rcases win with h|h
  · left;omega
  right;omega

#print axioms acr_examples
#print axioms acr_widths

end FiveSeedForest
