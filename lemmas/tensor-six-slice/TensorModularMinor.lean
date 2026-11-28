import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A modular certificate for tangent spaces of rank-one complex tensors

A nonzero square minor modulo two of the integer tangent matrix yields
surjectivity over the complex numbers. For selected columns the certificate
only needs the parity of an integer determinant.
-/

namespace TensorModularMinor
open Matrix Function
open scoped BigOperators

theorem surjective_of_binary_minor {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (e : I → J)
    (h : ((A.submatrix id e).map (Int.castRingHom (ZMod 2))).det ≠ 0) :
    Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let B := A.submatrix id e
  have hz : B.det ≠ 0 := by
    intro z
    apply h
    change ((Int.castRingHom (ZMod 2)).mapMatrix B).det = 0
    rw [← RingHom.map_det,z,map_zero]
  have hc : (B.map (Int.castRingHom ℂ)).det ≠ 0 := by
    change ((Int.castRingHom ℂ).mapMatrix B).det ≠ 0
    rw [← RingHom.map_det]
    change (B.det : ℂ) ≠ 0
    exact_mod_cast hz
  have onto : Surjective (B.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hc))
  let P : Matrix J I ℂ := fun j i => if e i=j then 1 else 0
  have sub : A.map (Int.castRingHom ℂ) * P = B.map (Int.castRingHom ℂ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [P,mul_ite,B,Matrix.map_apply]
  intro y
  obtain ⟨u,hu⟩ := onto y
  exact ⟨P.mulVec u, by rw [Matrix.mulVec_mulVec,sub]; exact hu⟩

def tangentMatrix {a b c r : ℕ} (x : Fin r → Fin a → ℤ) (y : Fin r → Fin b → ℤ)
    (z : Fin r → Fin c → ℤ) :
    Matrix (Fin a × Fin b × Fin c) (Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) ℤ :=
  fun row col => match col.2 with
  | .inl l => if l=row.1 then y col.1 row.2.1 * z col.1 row.2.2 else 0
  | .inr (.inl l) => if l=row.2.1 then x col.1 row.1 * z col.1 row.2.2 else 0
  | .inr (.inr l) => if l=row.2.2 then x col.1 row.1 * y col.1 row.2.1 else 0

theorem tangent_spans_of_binary_minor {a b c r : ℕ}
    (x : Fin r → Fin a → ℤ) (y : Fin r → Fin b → ℤ) (z : Fin r → Fin c → ℤ)
    (e : Fin a × Fin b × Fin c → Fin r × (Fin a ⊕ Fin b ⊕ Fin c))
    (h : (((tangentMatrix x y z).submatrix id e).map (Int.castRingHom (ZMod 2))).det ≠ 0) :
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k =
        ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)) := by
  intro T
  obtain ⟨g,hg⟩ := surjective_of_binary_minor (tangentMatrix x y z) e h
    (fun row => T row.1 row.2.1 row.2.2)
  refine ⟨(fun t i => g (t,.inl i)),(fun t j => g (t,.inr (.inl j))),
    (fun t k => g (t,.inr (.inr k))),fun i j k => ?_⟩
  have entry := congrFun hg (i,j,k)
  rw [← entry]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    tangentMatrix, Matrix.map_apply, apply_ite, Finset.sum_add_distrib,
    mul_comm, mul_assoc, add_assoc]

#print axioms surjective_of_binary_minor
#print axioms tangent_spans_of_binary_minor
end TensorModularMinor
