import Mathlib.Algebra.FreeAlgebra
import Mathlib.Tactic.NoncommRing

/-! The exact first hypothesis of the merged reduction #30659, by @xlh1551. -/
namespace OMA.R_mo_478169_R1

def H1 : Prop :=
  ∀ (S : Type) [Ring S] (f : FreeAlgebra ℤ Bool → S),
    (∀ u v, f (u*v) = f u * f v) → (∀ u, f (1+u) = 1+f u) →
    let x := FreeAlgebra.ι ℤ false
    let y := FreeAlgebra.ι ℤ true
    let c := x*y-y*x
    let q := (x+y)*x
    f (c+q) = f c + f q

end OMA.R_mo_478169_R1
