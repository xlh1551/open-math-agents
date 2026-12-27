import ZygophyllumLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zph_three_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r) (gap : r+4=3*p) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    let a := Nat.log 2 r
    ((2*j≤e ∧ 3*((u+1)/2)+16≤a) ∨ 3*u+16≤a ∨ (e<2*j ∧ 9≤u ∧ 3*u≤a+2)) →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u a win
  obtain ⟨c,test⟩ := zph_three rp.pos win
  have shift : r+1=3*(p-1) := by omega
  exact zph_point (Z:=1) H free pp rp fac (by decide) (by decide) shift (by decide) test

theorem zph_at_628 {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r)
    (gap : r+4=3*p) (bits : 628≤Nat.log 2 r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    (u≤210 ∨ (2*j≤e ∧ u≤408)) → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u win
  have ou : u%2=1 := by
    have odd := H.residue
    unfold u e elmDistance
    omega
  apply zph_three_point H free pp rp fac gap
  change (2*j≤e ∧ 3*((u+1)/2)+16≤Nat.log 2 r) ∨ 3*u+16≤Nat.log 2 r ∨
    (e<2*j ∧ 9≤u ∧ 3*u≤Nat.log 2 r+2)
  omega

#print axioms zph_three_point
#print axioms zph_at_628

end FiveSeedForest
