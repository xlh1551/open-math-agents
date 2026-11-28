import TensorRadix
namespace TensorRadix
open Matrix Function

theorem complex_of_modular_inverse {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (p : ℕ) [Fact p.Prime] (A : Matrix I J ℕ)
    (h : ∃ V : Matrix J I (ZMod p), A.map (Nat.castRingHom (ZMod p)) * V = 1) :
    Surjective (A.map (Nat.castRingHom ℂ)).mulVec := by
  classical
  obtain ⟨V,hV⟩ := h
  let AZ := A.map (Nat.castRingHom ℤ)
  let W : Matrix J I ℤ := fun j i => (V j i).val
  let D := AZ*W
  have hw : W.map (Int.castRingHom (ZMod p)) = V := by
    ext j i
    change (((V j i).val : ℤ) : ZMod p) = V j i
    simp
  have hd : (Int.castRingHom (ZMod p)).mapMatrix D = 1 := by
    change (AZ*W).map (Int.castRingHom (ZMod p)) = 1
    rw [Matrix.map_mul,hw]
    simpa [AZ, Matrix.map_map, Function.comp_def] using hV
  have zdet : D.det ≠ 0 := by
    intro zero
    have := (Int.castRingHom (ZMod p)).map_det D
    rw [hd,Matrix.det_one,zero,map_zero] at this
    exact zero_ne_one this
  have cc : ((Int.castRingHom ℂ).mapMatrix D).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (D.det : ℂ) ≠ 0
    exact_mod_cast zdet
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr cc))
  intro target
  obtain ⟨q,hq⟩ := onto target
  refine ⟨(W.map (Int.castRingHom ℂ)).mulVec q,?_⟩
  rw [Matrix.mulVec_mulVec]
  change ((AZ*W).map (Int.castRingHom ℂ)).mulVec q = target at hq
  rw [Matrix.map_mul] at hq
  simpa [AZ,Matrix.map_map,Function.comp_def] using hq

#print axioms complex_of_modular_inverse
end TensorRadix
