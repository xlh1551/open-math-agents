import TensorRectGrowth
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace TensorSixGrowth
open CriticalTensor Matrix Function

/-- A zero first or second factor can be replaced by the all-ones vector: the surviving
derivative terms remain available by setting the newly introduced variations to zero. -/
theorem regularize {a b c r : ℕ} (s : Spans (a+1) (b+1) c r) :
    ∃ x : Fin r → Fin (a+1) → ℂ, ∃ y : Fin r → Fin (b+1) → ℂ, ∃ z : Fin r → Fin c → ℂ,
    (∀ t, ∃ i, x t i ≠ 0) ∧ (∀ t, ∃ j, y t j ≠ 0) ∧
    ∀ T : Fin (a+1) → Fin (b+1) → Fin c → ℂ,
      ∃ u : Fin r → Fin (a+1) → ℂ, ∃ v : Fin r → Fin (b+1) → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  classical
  obtain ⟨x,y,z,h⟩ := s
  let nz {n : ℕ} (v : Fin (n+1) → ℂ) := if v=0 then fun _ => 1 else v
  have some {n : ℕ} (v : Fin (n+1) → ℂ) : ∃ i, nz v i ≠ 0 := by
    by_cases hv : v=0
    · exact ⟨0,by simp [nz,hv]⟩
    · by_contra! no
      exact hv (funext (fun i => by simpa [nz,hv] using no i))
  refine ⟨fun t => nz (x t),fun t => nz (y t),z,fun t => some _,fun t => some _,?_⟩
  intro T
  obtain ⟨u,v,w,eq⟩ := h T
  refine ⟨fun t i => if y t=0 then 0 else u t i,
    fun t j => if x t=0 then 0 else v t j,
    fun t k => if x t=0 ∨ y t=0 then 0 else w t k,?_⟩
  intro i j k
  rw [eq]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hx : x t=0 <;> by_cases hy : y t=0 <;> simp [nz,hx,hy]

/-- Remove two scalar redundancies per rank-one point by fixing one nonzero coordinate
in each of its first two factors. -/
theorem necessary {a b c r : ℕ} (s : Spans (a+1) (b+1) c r) :
    (a+1)*(b+1)*c ≤ r*(a+b+c) := by
  classical
  obtain ⟨x,y,z,hx,hy,h⟩ := regularize s
  choose ix px using hx
  choose iy py using hy
  let M : Matrix (Fin (a+1) × Fin (b+1) × Fin c) (Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) ℂ :=
    fun ⟨i,j,k⟩ ⟨t,col⟩ => match col with
      | .inl f => if (ix t).succAbove f=i then y t j*z t k else 0
      | .inr (.inl f) => if (iy t).succAbove f=j then x t i*z t k else 0
      | .inr (.inr f) => if f=k then x t i*y t j else 0
  have padded {d : ℕ} (e : Fin (d+1)) (v : Fin (d+1) → ℂ) (hv : v e=0)
      (i : Fin (d+1)) (c : ℂ) :
      (∑ f : Fin d, (if e.succAbove f=i then c else 0)*v (e.succAbove f)) = c*v i := by
    have split := Fin.sum_univ_succAbove (fun f => (if f=i then c else 0)*v f) e
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at split ⊢
    simpa [hv] using split.symm
  have onto : Surjective M.mulVec := by
    intro target
    obtain ⟨u,v,w,eq⟩ := h (fun i j k => target (i,j,k))
    let A (t : Fin r) := u t (ix t)/x t (ix t)
    let B (t : Fin r) := v t (iy t)/y t (iy t)
    let du (t : Fin r) (i : Fin (a+1)) := u t i - A t*x t i
    let dv (t : Fin r) (j : Fin (b+1)) := v t j - B t*y t j
    let dw (t : Fin r) (k : Fin c) := w t k+(A t+B t)*z t k
    have ux (t : Fin r) : du t (ix t)=0 := by simp [du,A,px t]
    have vy (t : Fin r) : dv t (iy t)=0 := by simp [dv,B,py t]
    refine ⟨fun ⟨t,d⟩ => d.elim (fun f => du t ((ix t).succAbove f))
      (Sum.elim (fun f => dv t ((iy t).succAbove f)) (dw t)),?_⟩
    funext ⟨i,j,k⟩
    rw [eq i j k]
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,M,Sum.elim_inl,Sum.elim_inr]
    apply Finset.sum_congr rfl
    intro t _
    rw [padded (ix t) (du t) (ux t),padded (iy t) (dv t) (vy t)]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    dsimp only [du,dv,dw]
    ring
  have dim := LinearMap.finrank_le_finrank_of_surjective (f := M.mulVecLin) onto
  simpa [Module.finrank_pi,Fintype.card_prod,Fintype.card_sum,Nat.mul_assoc,Nat.add_assoc] using dim

#print axioms necessary
end TensorSixGrowth
