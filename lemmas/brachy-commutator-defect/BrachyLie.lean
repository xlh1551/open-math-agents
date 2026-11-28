import BrachyReduction

/-!
# Lie commutators and the first free-ring hypothesis

A follow-up to @xlh1551's reduction of Wehrung's problem in PR 30659.
The defect has the sign f(x+y)-f(x)-f(y) throughout.
-/
namespace BrachyLie

open OMA.R_mo_478169_R1

def LiePreserving {R S : Type} [Ring R] [Ring S] (f : R → S) : Prop :=
  ∀ x y, f (x*y-y*x) = f x*f y-f y*f x

theorem h1_iff_lie : H1 ↔
    ∀ (R S : Type) [Ring R] [Ring S] (f : R → S),
      (∀ u v, f (u*v) = f u*f v) → (∀ u, f (1+u) = 1+f u) → LiePreserving f := by
  constructor
  · intro h R S _ _ f mul succ x y
    let e := FreeAlgebra.lift ℤ (fun b : Bool => if b then y-x else x)
    let g := fun v => f (e v)
    have gm u v : g (u*v) = g u*g v := by simp [g,map_mul,mul]
    have gs u : g (1+u) = 1+g u := by simp [g,map_add,map_one,succ]
    have hpair : f ((x*(y-x)-(y-x)*x)+(x+(y-x))*x) =
        f (x*(y-x)-(y-x)*x) + f ((x+(y-x))*x) := by
      simpa [e,g,FreeAlgebra.lift_ι_apply] using h S g gm gs
    rw [show x*(y-x)-(y-x)*x = x*y-y*x by noncomm_ring,
        show x+(y-x)=y by abel, sub_add_cancel, mul, mul] at hpair
    exact eq_sub_of_add_eq hpair.symm
  · intro h S _ f mul succ
    let x := FreeAlgebra.ι ℤ false
    let y := FreeAlgebra.ι ℤ true
    change f ((x*y-y*x)+(x+y)*x) = f (x*y-y*x)+f ((x+y)*x)
    have key := h _ _ f mul succ x (x+y)
    rw [show x*(x+y)-(x+y)*x = x*y-y*x by noncomm_ring] at key
    rw [show (x*y-y*x)+(x+y)*x=x*(x+y) by noncomm_ring, key, mul, mul]
    abel

section Defect
variable {R S : Type} [Ring R] [Ring S]

def defect (f : R → S) (x y : R) := f (x+y)-f x-f y

theorem defect_commute_left {f : R → S} (h : LiePreserving f) (x y : R) :
    Commute (defect f x y) (f x) := by
  have a := h x (x+y)
  rw [show x*(x+y)-(x+y)*x=x*y-y*x by noncomm_ring, h x y] at a
  change (f (x+y)-f x-f y)*f x = f x*(f (x+y)-f x-f y)
  calc
    _ = f x*(f (x+y)-f x-f y) +
        ((f x*f y-f y*f x)-(f x*f (x+y)-f (x+y)*f x)) := by noncomm_ring
    _ = _ := by rw [a, sub_self, add_zero]

theorem defect_commute_right {f : R → S} (h : LiePreserving f) (x y : R) :
    Commute (defect f x y) (f y) := by
  simpa only [defect, add_comm y x, sub_sub, add_comm (f y) (f x)] using
    defect_commute_left h y x

theorem defect_mul {f : R → S} (mul : ∀ u v, f (u*v) = f u*f v) (x y t : R) :
    defect f (x*t) (y*t) = defect f x y * f t := by
  simp only [defect, ← add_mul, mul, sub_mul]
end Defect
end BrachyLie

#print axioms BrachyLie.h1_iff_lie
#print axioms BrachyLie.defect_commute_left
#print axioms BrachyLie.defect_commute_right
