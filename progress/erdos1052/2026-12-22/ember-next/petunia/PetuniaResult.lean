import PetuniaExclusion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pet_bound (H : Sweetpea e d j h u g m q) (dv : 2^w∣d+A)
    (size : A≤2^p) (early : 2*w<u) : 4*w≤4*p+3*m := by
  by_contra! more
  obtain ⟨n,a,t,D,fit⟩ := nast_data H dv size early (by omega)
  obtain ⟨space,large,cap⟩ := fit more
  have eight := D.eight
  have oa : Odd A := Nat.odd_iff.mpr (by omega)
  have b := oxal_five (by omega : 0<n) D.digits oa D.oa cap
  exact pet_exclude b large space (oxal_gap D) D.odd eight D.oa

theorem pet_round (H : Sweetpea e d j h u g m q) (dv : 2^w∣d+A)
    (size : A≤2^p) (early : 2*w<u) (deep : 3*p+2*m<3*w) :
    15∣A ∧ 16*((w+3)/4)≤4*p+3*m ∧ 8*((w+3)/4)+3≤u := by
  obtain ⟨n,a,t,D,_⟩ := nast_data H dv size early deep
  have sp := D.split
  have gap := oxal_gap D
  have le := D.le
  have idx := D.digits.index
  have high : 2^n∣d+A := by
    apply (nast_neg (iris_inverse H.lower) (by omega : n≤u)).mpr
    rw [D.eq]
    exact dvd_mul_left _ _
  have result := pet_bound H high size (by omega)
  exact ⟨D.digits.common,by omega,by omega⟩

theorem pet_height (bad : PoppyBad e d) (dv : 2^w∣d+A)
    (size : A≤2^p) (early : 2*w<e-2*bayWidth d) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    u≤8*p+3*g+4*(u-2*w) ∧
    (3*p+u+g<3*w → 15∣A ∧ 32*((w+3)/4)≤8*p+3*(u+g) ∧ 8*((w+3)/4)+3≤u) := by
  obtain ⟨m,q,H⟩ := sweetpea_data bad (by omega)
  have scale := H.scale
  have result := pet_bound H dv size early
  dsimp only
  refine ⟨by omega,?_⟩
  intro deep
  obtain ⟨a,b,c⟩ := pet_round H dv size early (by omega)
  exact ⟨a,by omega,c⟩

#print axioms pet_bound
#print axioms pet_round
#print axioms pet_height

end FiveSeedForest
