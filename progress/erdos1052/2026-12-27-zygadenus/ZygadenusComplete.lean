import ZygadenusWindow
import ZygadenusForty
import ZygadenusThree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zyg_examples {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    ((p%8=5 ∧ r+4=3*p ∧ (u≤20 ∨ (e<2*j ∧ u≤24))) ∨
     (p%4=1 ∧ r+4=41*p ∧ u≤20)) → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u win
  by_contra! miss
  have bad : PoppyBad e d := ⟨n,S,H,free,rfl,miss⟩
  have pos := pp.pos
  rcases win with ⟨res,shape,width⟩|⟨res,shape,width⟩
  · have ou : u%2=1 := by
      have odd := H.residue
      unfold u e elmDistance
      omega
    have shift : r+1=3*(p-1) := by omega
    have align := zyg_align pp fac (by omega) shift (by decide) (by decide)
    obtain ⟨below,above⟩ := zyg_three res shape ou
    refine zyg_no_negative (u:=u) bad rfl pp fac (Or.inl rfl) shift
      (Or.inr ⟨rfl,align⟩) ⟨?_,?_⟩
    · intro low
      change 2*j≤e at low
      exact below (by omega)
    · intro _
      exact above (by omega)
  have shift : r=41*(p-1)+37 := by omega
  have align := ybl_align pp fac res shift (by decide) (by decide)
  exact zyg_no_positive (u:=u) bad rfl pp fac (Or.inl rfl) shift
    (Or.inr ⟨rfl,align⟩) (zyg_forty bad rfl pp fac shift width)

#print axioms zyg_examples

end FiveSeedForest
