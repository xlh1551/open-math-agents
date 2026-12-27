import AbutilonLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_five_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r) (gap : r+8=3*p) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    let a := Nat.log 2 r
    ((2*j≤e ∧ 3*((u+1)/2)+31≤a) ∨ 3*u+31≤a ∨ (e<2*j ∧ 15≤u ∧ 3*u≤a+4)) →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u a win
  obtain ⟨c,test⟩ := abt_five rp.pos win
  have shift : r+5=3*(p-1) := by omega
  exact abt_point (Z:=1) (k:=3) H free pp rp fac (by decide) (by decide) shift (by decide) test

theorem abt_at_617 {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r)
    (gap : r+8=3*p) (bits : 617≤Nat.log 2 r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    (u≤208 ∨ (2*j≤e ∧ u≤390)) → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u win
  have ou : u%2=1 := by
    have odd := H.residue
    unfold u e elmDistance
    omega
  apply abt_five_point H free pp rp fac gap
  change (2*j≤e ∧ 3*((u+1)/2)+31≤Nat.log 2 r) ∨ 3*u+31≤Nat.log 2 r ∨
    (e<2*j ∧ 15≤u ∧ 3*u≤Nat.log 2 r+4)
  omega

#print axioms abt_five_point
#print axioms abt_at_617

end FiveSeedForest
