import BrachyLie

/-!
# Central, commutator-annihilating additive defects

Credit: @xlh1551. The theorem is conditional on preservation of Lie commutators.
No commutativity, cancellation, or absence of zero divisors is assumed.
-/
namespace BrachyLie

variable {R S : Type} [Ring R] [Ring S] {f : R → S}
variable (mul : ∀ u v, f (u*v)=f u*f v) (succ : ∀ u, f (1+u)=1+f u)
variable (lie : LiePreserving f)

include succ in
private theorem defect_shift_right (x y : R) :
    defect f x (1+y)=defect f x y := by
  rw [defect, defect, show x+(1+y)=1+(x+y) by abel, succ, succ]
  abel

private theorem commute_sub_left_summand {D A B : S} (h : Commute D (A+B)) (hb : Commute D B) :
    Commute D A := by
  have e := h.eq
  rw [mul_add, add_mul, hb.eq] at e
  exact add_right_cancel e

include mul lie in
private theorem simultaneous (x y t : R) :
    Commute (defect f x y * f t) (f y*f t) := by
  simpa only [defect_mul mul, mul] using defect_commute_right lie (x*t) (y*t)

include mul succ lie

private theorem tail_self (x y t : R) : Commute (defect f x y*f t) (f t) := by
  have shifted := simultaneous mul lie x (1+y) t
  rw [defect_shift_right succ, succ, add_mul, one_mul] at shifted
  exact commute_sub_left_summand shifted (simultaneous mul lie x y t)

/-- Every additive defect centralizes the whole multiplicative image. -/
theorem defect_centralizes_image (x y t : R) : Commute (defect f x y) (f t) := by
  let D := defect f x y
  let U := f t
  have kill (s : R) : (D*f s-f s*D)*f s=0 := by
    have e := (tail_self mul succ lie x y s).eq
    rw [sub_mul, mul_assoc (f s) D, e, sub_self]
  have before := kill t
  have after := kill (1+t)
  rw [succ, show D*(1+U)-(1+U)*D=D*U-U*D by noncomm_ring,
    mul_add, mul_one, before, add_zero] at after
  exact sub_eq_zero.mp after

/-- A defect kills every commutator involving the image of its second input. -/
theorem defect_annihilates_one_input (x y u : R) :
    defect f x y*(f u*f y-f y*f u)=0 := by
  let D := defect f x y
  let Y := f y
  have aux (t : R) : D*(f t*Y-Y*f t)*f t=0 := by
    have h := (simultaneous mul lie x y t).eq
    have comm : Commute D (Y*f t) :=
      (defect_centralizes_image mul succ lie x y y).mul_right
        (defect_centralizes_image mul succ lie x y t)
    change (D*f t)*(Y*f t) = (Y*f t)*(D*f t) at h
    rw [← mul_assoc (Y*f t) D (f t), ← comm.eq] at h
    calc
      _ = (D*f t)*(Y*f t)-D*(Y*f t)*f t := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr h
  have z := aux (1+u)
  rw [succ, show (1+f u)*Y-Y*(1+f u)=f u*Y-Y*f u by noncomm_ring,
    mul_add, mul_one, aux u, add_zero] at z
  exact z

/-- In every target ring, each additive defect annihilates every image
commutator, even if the four inputs are unrelated. -/
theorem defect_annihilates_image_commutators (x y u v : R) :
    defect f x y * (f u*f v-f v*f u)=0 := by
  let D := defect f x y
  let U := f u
  have kill (t : R) : D*f t*(U*f t-f t*U)=0 := by
    have a := defect_annihilates_one_input mul succ lie (x*t) (y*t) u
    have b := defect_annihilates_one_input mul succ lie (x*t) ((1+y)*t) u
    rw [defect_mul mul, mul] at a
    rw [defect_mul mul, defect_shift_right succ, mul, succ, add_mul, one_mul] at b
    change D*f t*(U*(f t+f y*f t)-(f t+f y*f t)*U)=0 at b
    rw [show U*(f t+f y*f t)-(f t+f y*f t)*U =
      (U*f t-f t*U)+(U*(f y*f t)-(f y*f t)*U) by noncomm_ring,
      mul_add, a, add_zero] at b
    exact b
  have e := kill (1+v)
  rw [succ, show U*(1+f v)-(1+f v)*U=U*f v-f v*U by noncomm_ring,
    mul_add, mul_one, add_mul, kill v, add_zero] at e
  exact e

/-- One right-cancellable nonzero image commutator suffices for global additivity. -/
theorem additive_of_regular_commutator (u v : R)
    (reg : ∀ d : S, d*(f u*f v-f v*f u)=0 → d=0) (x y : R) :
    f (x+y)=f x+f y := by
  have e := reg _ (defect_annihilates_image_commutators mul succ lie x y u v)
  exact sub_eq_zero.mp (by simpa only [defect, sub_sub] using e)

/-- Over a ring without zero divisors, a single noncommuting image pair
forces global additivity. -/
theorem additive_of_noncommuting_range [NoZeroDivisors S] (u v : R)
    (h : ¬ Commute (f u) (f v)) (x y : R) : f (x+y)=f x+f y := by
  apply additive_of_regular_commutator mul succ lie u v _ x y
  intro d e
  exact (mul_eq_zero.mp e).resolve_right (fun z => h (sub_eq_zero.mp z))

end BrachyLie

#print axioms BrachyLie.defect_centralizes_image
#print axioms BrachyLie.defect_annihilates_one_input
#print axioms BrachyLie.defect_annihilates_image_commutators
#print axioms BrachyLie.additive_of_regular_commutator

#print axioms BrachyLie.additive_of_noncommuting_range
