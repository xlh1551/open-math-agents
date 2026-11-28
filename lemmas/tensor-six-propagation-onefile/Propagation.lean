import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin

/- Friedland's six-slice propagation step from @mattdorman's reduction #14831.
The graded matrix argument and crossing lemma come from @mattdorman's merged
#13485. The border-only iteration, small integral certificates and assembly
are by @xlh1551. Source work is on the owner's fork. -/

/-!
# A modular certificate for tangent spaces of rank-one complex tensors

A nonzero square minor modulo two of the integer tangent matrix yields
surjectivity over the complex numbers. For selected columns the certificate
only needs the parity of an integer determinant.
-/

namespace TensorModularMinor
open Matrix Function
open scoped BigOperators

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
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

end TensorModularMinor

/-! Rectangular growth and the width-two crossing theorem by @mattdorman, from merged project proof #13485. The growth argument below is reproduced with focused imports and classical decidability. https://github.com/lefttosolve2/open-math-agents/pull/13485 -/

open scoped Classical
noncomputable section

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/- A diagonal block with a regular coordinate part of length h and a base of length d. -/
def Border (a d h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ, ∃ Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ,
  ∃ x : Fin base → Fin a → ℂ, ∃ y z : Fin base → Fin d → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin d) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V W : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ v w : Fin base → Fin h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

/- Two independent regular groups interact through one partial variation
of each point in the opposite group. -/
def Cross (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i*(v t j*z t k) + x₁ t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor

/- A tangent witness on the two width-h borders of a rectangular d-by-e base. -/
def RectBorder (a d e h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ,
    ∃ Y : Fin extra → (Fin h ⊕ Fin d) → ℂ, ∃ Z : Fin extra → (Fin h ⊕ Fin e) → ℂ,
    ∃ x : Fin base → Fin a → ℂ, ∃ y : Fin base → Fin d → ℂ, ∃ z : Fin base → Fin e → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin e) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ W : Fin extra → (Fin h ⊕ Fin e) → ℂ, ∃ v w : Fin base → Fin h → ℂ,
      ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

end CriticalTensor

namespace CriticalTensor.RectGrowth

open MvPolynomial

/- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/- Separate specializations can verify blocks depending on the same parameters:
the product of their certificate polynomials is nonzero over the complex numbers. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/- A priority for each sector is enough. Distinct sectors at the same priority
are disjoint on their diagonal rows and columns. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma graded_surjective {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
    (f : R → S) (g : C → S) (priority : S → Fin 3) (A : Matrix R C ℂ)
    (zero_above : ∀ i j, f i ≠ g j → priority (f i) ≤ priority (g j) → A i j=0)
    (local_maps : ∀ s : S, Function.Surjective
      (A.submatrix (fun i : {i // f i=s} => i.val) (fun j : {j // g j=s} => j.val)).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  have hpre (j : R) : ∃ v : {k // g k=f j} → ℂ, ∀ i : {i // f i=f j},
      (∑ k, A i.val k.val * v k) = if i.val=j then 1 else 0 := by
    obtain ⟨v,hv⟩ := local_maps (f j) fun i => if i.val=j then 1 else 0
    exact ⟨v,fun i => congrFun hv i⟩
  choose v hv using hpre
  let B : Matrix C R ℂ := fun k j => if h : g k=f j then v j ⟨k,h⟩ else 0
  let L := A*B
  have entries (i j : R) : L i j = ∑ k : {k // g k=f j}, A i k.val*v j k := by
    change (∑ k : C, A i k*(if h : g k=f j then v j ⟨k,h⟩ else 0)) = _
    let F (k : C) := A i k * (if h : g k=f j then v j ⟨k,h⟩ else 0)
    have e := (Equiv.sumCompl (fun k : C => g k=f j)).sum_comp F
    rw [Fintype.sum_sum_type] at e
    have hp (q : {k // g k=f j}) : g q.val=f j := q.property
    have hn (q : {k // g k≠f j}) : g q.val≠f j := q.property
    simpa [F,hp,hn] using e.symm
  have off (i j : R) (h : f i ≠ f j) (hle : priority (f i) ≤ priority (f j)) : L i j=0 := by
    rw [entries]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_above i k.val (by simpa only [k.property] using h)
      (by simpa only [k.property] using hle),zero_mul]
  have triangular : L.BlockTriangular (fun i => OrderDual.toDual (priority (f i))) := by
    intro i j h
    change priority (f i) < priority (f j) at h
    exact off i j (fun he => (ne_of_lt h) (congrArg priority he)) (le_of_lt h)
  have diag (s : (Fin 3)ᵒᵈ) : L.toSquareBlock (fun i => OrderDual.toDual (priority (f i))) s = 1 := by
    ext i j
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    have hlev : priority (f i)=priority (f j) := hi.trans hj.symm
    change L i j = _
    by_cases hij : f i=f j
    · rw [entries,hv j ⟨i,hij⟩,Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    · rw [off i j hij (le_of_eq hlev),Matrix.one_apply]
      simp [show i ≠ j from fun h => hij (congrArg f h)]
  have detL : L.det=1 := by rw [triangular.det_fintype]; simp [diag]
  have hL : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [detL]; exact isUnit_one))
  intro y
  obtain ⟨z,hz⟩ := hL y
  refine ⟨B.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz

/- Transfer the row equations of a finite template to a global sector. Every
row needed by the sector has a local representative. Coincident selected
columns can be combined by summing their coefficients. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma cover_matrix {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
    (A : Matrix R C ℂ) (L : Matrix I J ℂ) (rmap : I → R) (cmap : J → C)
    (hR : Function.Surjective rmap) (hM : ∀ i j, A (rmap i) (cmap j)=L i j)
    (hs : Function.Surjective L.mulVec) : Function.Surjective A.mulVec := by
  classical
  let E : Matrix C J ℂ := fun k j => if k=cmap j then 1 else 0
  have hcols (i j) : (A*E) (rmap i) j=L i j := by
    rw [Matrix.mul_apply]
    simpa [E,mul_ite,Finset.sum_ite_eq'] using hM i j
  intro y
  obtain ⟨z,hz⟩ := hs (fun i => y (rmap i))
  refine ⟨E.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  funext r
  obtain ⟨i,rfl⟩ := hR r
  change (∑ j, (A*E) (rmap i) j*z j) = _
  simpa only [hcols,Matrix.mulVec,dotProduct] using congrFun hz i

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

open MvPolynomial

structure Dimensions where
  a : ℕ
  d : ℕ
  e : ℕ
  h : ℕ
  base : ℕ
  extra : ℕ

variable (p : Dimensions)

abbrev Pt (G : Type) := Fin p.base ⊕ (G × Fin p.extra)
abbrev Axis (n : ℕ) (G : Type) := Fin n ⊕ (G × Fin p.h)
abbrev LocalAxis (n : ℕ) := Fin p.h ⊕ Fin n
abbrev Dir (I J : Type) := Fin p.a ⊕ (I ⊕ J)
abbrev V (G : Type) := (Fin p.base × Dir p (Fin p.d) (Fin p.e)) ⊕ (G × Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e))
abbrev RR (G : Type) := Fin p.a × Axis p p.d G × Axis p p.e G
abbrev CC (G : Type) := Pt p G × Dir p (Axis p p.d G) (Axis p p.e G)
abbrev Pair (G : Type) := {z : G × G // z.1 ≠ z.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := (Fin p.h × Fin p.e) ⊕ ((Fin p.d × Fin p.h) ⊕ (Fin p.h × Fin p.h))

def arms : Arm p → LocalAxis p p.d × LocalAxis p p.e
  | .inl (j,k) => (.inl j,.inr k)
  | .inr (.inl (j,k)) => (.inr j,.inl k)
  | .inr (.inr (j,k)) => (.inl j,.inl k)

def loc {G : Type} {n : ℕ} (g : G) : LocalAxis p n → Axis p n G
  | .inl u => .inr (g,u)
  | .inr j => .inl j

def Row {G : Type} : Sector G → Type
  | .inl _ => Fin p.a × Fin p.d × Fin p.e
  | .inr (.inl _) => Fin p.a × Arm p
  | .inr (.inr _) => Fin p.a × Fin p.h × Fin p.h

def Col {G : Type} : Sector G → Type
  | .inl _ => Fin p.base × Dir p (Fin p.d) (Fin p.e)
  | .inr (.inl _) => (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h))
  | .inr (.inr _) => Fin p.extra × (Fin p.h ⊕ Fin p.h)

instance {G : Type} (s : Sector G) : Fintype (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : Fintype (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance

def row {G : Type} : (s : Sector G) → Row p s → RR p G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc p g (arms p z).1,loc p g (arms p z).2)
  | .inr (.inr q),(i,j,k) => (i,.inr (q.val.1,j),.inr (q.val.2,k))

def col {G : Type} : (s : Sector G) → Col p s → CC p G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc p g) (loc p g)))
  | .inr (.inl g),.inr (t,.inl h) => (.inl t,.inr (.inl (.inr (g,h))))
  | .inr (.inl g),.inr (t,.inr h) => (.inl t,.inr (.inr (.inr (g,h))))
  | .inr (.inr q),(t,.inl h) => (.inr (q.val.2,t),.inr (.inl (.inr (q.val.1,h))))
  | .inr (.inr q),(t,.inr h) => (.inr (q.val.1,t),.inr (.inr (.inr (q.val.2,h))))

def lev {G : Type} : Sector G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

def A (x : V p G → K) : Pt p G → Fin p.a → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))

def tail {n : ℕ} (b : Fin p.base → Fin n → K) (B : G → Fin p.extra → LocalAxis p n → K) : Pt p G → Axis p n G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (.inr j)
  | .inr (g,t),.inr (h,i) => if h=g then B g t (.inl i) else 0

def B (x : V p G → K) := tail p (n:=p.d) (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V p G → K) := tail p (n:=p.e) (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def tangent (x : V p G → K) (r : RR p G) : CC p G → K
  | (t,.inl h) => if h=r.1 then B p x t r.2.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A p x t r.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A p x t r.1 * B p x t r.2.1 else 0

def full (x : V p G → K) : Matrix (Σ s : Sector G, Row p s) (Σ s : Sector G, Col p s) K :=
  fun r c => tangent p x (row p r.1 r.2) (col p c.1 c.2)

def block (x : V p G → K) (s : Sector G) : Matrix (Row p s) (Col p s) K :=
  fun r c => tangent p x (row p s r) (col p s c)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma tail_loc {n : ℕ} (b : Fin p.base → Fin n → K) (H : G → Fin p.extra → LocalAxis p n → K)
    (g : G) (t : Fin p.extra) (j : LocalAxis p n) : tail p b H (.inr (g,t)) (loc p g j) = H g t j := by
  cases j <;> simp [tail,loc]

omit [DecidableEq G] in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma loc_eq {n : ℕ} (g : G) (j k : LocalAxis p n) : loc p g j=loc p g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private lemma tail_map {L : Type} [CommSemiring L] {n : ℕ} (φ : K →+* L) (b : Fin p.base → Fin n → K)
    (H : G → Fin p.extra → LocalAxis p n → K) (t : Pt p G) (j : Axis p n G) :
    φ (tail p b H t j) = tail p (fun t j => φ (b t j)) (fun g t j => φ (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|⟨h,j⟩ <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma block_eval (x : V p G → ℂ) (s : Sector G) :
    (block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s).map (eval x) = block p x s := by
  ext r j
  change eval x (tangent p MvPolynomial.X (row p s r) (col p s j)) = tangent p x (row p s r) (col p s j)
  generalize hc : col p s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [tangent,A,B,Cc,apply_ite,tail_map,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all

end

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma row_surj {G : Type} [DecidableEq G] : Function.Surjective (fun z : Σ s : Sector G, Row p s => row p z.1 z.2) := by
  rintro ⟨i,j|⟨g,j⟩,k|⟨l,k⟩⟩
  · exact ⟨⟨.inl (),i,j,k⟩,rfl⟩
  · exact ⟨⟨.inr (.inl l),i,.inr (.inl (j,k))⟩,rfl⟩
  · exact ⟨⟨.inr (.inl g),i,.inl (j,k)⟩,rfl⟩
  · by_cases h : g=l
    · subst l
      exact ⟨⟨.inr (.inl g),i,.inr (.inr (j,k))⟩,rfl⟩
    · exact ⟨⟨.inr (.inr ⟨(g,l),h⟩),i,j,k⟩,rfl⟩

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : Dimensions) {G : Type} [DecidableEq G]

def param (a : Fin p.base → Fin p.a → ℂ) (b : Fin p.base → Fin p.d → ℂ) (c : Fin p.base → Fin p.e → ℂ)
    (A : G → Fin p.extra → Fin p.a → ℂ) (B : G → Fin p.extra → LocalAxis p p.d → ℂ)
    (C : G → Fin p.extra → LocalAxis p p.e → ℂ) : V p G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma base_rank (hb : Spans p.a p.d p.e p.base) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inl ())).mulVec := by
  classical
  obtain ⟨a,b,c,hb⟩ := hb
  let x : V p G → ℂ := param p a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin p.base × Dir p (Fin p.d) (Fin p.e) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.base × Dir p (Fin p.d) (Fin p.e), tangent p x (i,.inl j,.inl k) (col p (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring

def target (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) : LocalAxis p p.d → LocalAxis p p.e → ℂ
  | .inl j,.inl k => y (i,.inr (.inr (j,k)))
  | .inl j,.inr k => y (i,.inl (j,k))
  | .inr j,.inl k => y (i,.inr (.inl (j,k)))
  | .inr _,.inr _ => 0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma target_arms (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) (r : Arm p) :
    target p y i (arms p r).1 (arms p r).2=y (i,r) := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma arms_hit (r : Arm p) : (arms p r).1.isLeft=true ∨ (arms p r).2.isLeft=true := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> simp [arms]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma border_rank (g : G) (hr : RectBorder p.a p.d p.e p.h p.base p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inl g))).mulVec := by
  classical
  obtain ⟨aa,bb,cc,a,b,c,hr⟩ := hr
  let x : V p G → ℂ := param p a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target p y)
  let z : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,h) => h.elim (vb t) (wb t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    tangent p x (i,loc p g (arms p r).1,loc p g (arms p r).2) (col p (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← target_arms p y i r,hu i _ _ (arms_hit p r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,x,param,A,B,Cc,z,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
      simp [tangent,col,x,param,A,B,Cc,tail,z,arms,loc,ite_mul,Finset.sum_ite_eq'] <;> ring

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma cross_rank (q : Pair G) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inr q))).mulVec := by
  classical
  obtain ⟨x₁,x₂,b,c,hc⟩ := hc
  let x : V p G → ℂ := param p 0 0 0 (fun g => if g=q.val.1 then x₁ else x₂)
    (fun _ t => Sum.elim (b t) 0) (fun _ t => Sum.elim (c t) 0)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨v,w,hw⟩ := hc fun i j k => y (i,j,k)
  let z : Fin p.extra × (Fin p.h ⊕ Fin p.h) → ℂ := fun (t,h) => h.elim (v t) (w t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    tangent p x (i,.inr (q.val.1,j),.inr (q.val.2,k)) (col p (.inr (.inr q)) s)*z s)=y (i,j,k)
  rw [hw,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq',q.property.symm]
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : Dimensions) {G : Type} [DecidableEq G] (x : V p G → ℂ)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private lemma arm_base (g : G) (r : Row p (.inr (.inl g))) (z : Col p (G:=G) (.inl ())) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,h|h|h⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private lemma arm_other (g h : G) (gh : g ≠ h) (r : Row p (.inr (.inl g))) (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail,gh,gh.symm]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private lemma pair_base (q : Pair G) (r : Row p (.inr (.inr q))) (z : Col p (G:=G) (.inl ())) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,h|h|h⟩ <;> simp [row,col,tangent,B,Cc,tail]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private lemma pair_arm (q : Pair G) (h : G) (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases q with ⟨⟨g,l⟩,hg⟩
  change g≠l at hg
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    by_cases he : g=h <;> by_cases hf : l=h <;>
    simp_all [row,col,tangent,loc,B,Cc,tail]
  all_goals grind

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private lemma pair_other (q q' : Pair G) (hpq : q≠q') (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inr q'))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inr q')) z)=0 := by
  rcases q with ⟨⟨a,b⟩,hab⟩
  rcases q' with ⟨⟨c,d⟩,hcd⟩
  have h : a=c → b≠d := by rintro rfl rfl; exact (hpq rfl).elim
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,v|v⟩ <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all [row,col,tangent,B,Cc,tail,eq_comm]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma off (s t : Sector G) (h : s≠t) (hl : lev s ≤ lev t) (r : Row p s) (z : Col p t) :
    tangent p x (row p s r) (col p t z)=0 := by
  rcases s with ⟨⟩|g|q <;> rcases t with ⟨⟩|h'|q'
  · exact (h rfl).elim
  · exact (by decide : ¬((2:Fin 3) ≤ 1)) hl |>.elim
  · exact (by decide : ¬((2:Fin 3) ≤ 0)) hl |>.elim
  · exact arm_base p x g r z
  · exact arm_other p x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1:Fin 3) ≤ 0)) hl |>.elim
  · exact pair_base p x q r z
  · exact pair_arm p x q h' r z
  · exact pair_other p x q q' (fun e => h (e ▸ rfl)) r z

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

open MvPolynomial

variable (p : Dimensions) {G : Type} [Fintype G] [DecidableEq G]

def actual (x : V p G → ℂ) : Matrix (RR p G) (CC p G) ℂ := tangent p x

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma common (hb : Spans p.a p.d p.e p.base) (hr : RectBorder p.a p.d p.e p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) : ∃ x : V p G → ℂ, Function.Surjective (actual p x).mulVec := by
  classical
  have each (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective (block p x s).mulVec := by
    rcases s with ⟨⟩|g|q
    · exact base_rank p hb
    · exact border_rank p g hr
    · exact cross_rank p q hc
  let M (s : Sector G) := block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s
  have openSet (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x,h⟩ := each s
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block p x s).mulVec := by simpa only [M,block_eval] using hx s
  have hfull : Function.Surjective (full p x).mulVec := by
    apply graded_surjective (fun r => r.1) (fun j => j.1) lev (full p x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off p x s t h ht i j
    · intro s
      apply cover_matrix _ (block p x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,cover_matrix (actual p x) (full p x) (fun r => row p r.1 r.2) (fun j => col p j.1 j.2)
    (row_surj p) (fun _ _ => rfl) hfull⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma action (x : V p G → ℂ) (z : CC p G → ℂ) (i : Fin p.a) (j : Axis p p.d G) (k : Axis p p.e G) :
    (actual p x).mulVec z (i,j,k) = ∑ t : Pt p G,
      (z (t,.inl i)*(B p x t j*Cc p x t k) + A p x t i*(z (t,.inr (.inl j))*Cc p x t k) +
      A p x t i*(B p x t j*z (t,.inr (.inr k)))) := by
  classical
  change (∑ w : CC p G, tangent p x (i,j,k) w*z w)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,ite_mul,Finset.sum_ite_eq']
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor

open RectGrowth

/- A base block, its border with one regular block, and an ordered pair of regular
blocks suffice to extend both axes by the same number of regular blocks. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma grow_rect (a d e h base extra t : ℕ) (hb : Spans a d e base)
    (hr : RectBorder a d e h base extra) (hc : Cross a h extra) :
    Spans a (d+h*t) (e+h*t) (base+extra*t) := by
  classical
  let p : Dimensions := ⟨a,d,e,h,base,extra⟩
  let G := Fin t
  let left : Fin (d+h*t) ≃ Axis p p.d G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let right : Fin (e+h*t) ≃ Axis p p.e G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let f : Fin (base+extra*t) ≃ Pt p G := Fintype.equivOfCardEq (by simp [G,p,Pt,Nat.mul_comm])
  obtain ⟨x,hx⟩ := common p (G:=G) hb hr hc
  refine ⟨fun t i => A p x (f t) i,fun t j => B p x (f t) (left j),fun t k => Cc p x (f t) (right k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (left.symm r.2.1) (right.symm r.2.2)
  refine ⟨fun t i => z (f t,.inl i),fun t j => z (f t,.inr (.inl (left j))),
    fun t k => z (f t,.inr (.inr (right k))),?_⟩
  intro i j k
  have hw := (congrFun hz (i,left j,right k)).symm
  simp only [Equiv.symm_apply_apply] at hw
  rw [action] at hw
  exact hw.trans (f.sum_comp (fun t => z (t,Sum.inl i)*(B p x t (left j)*Cc p x t (right k)) +
    A p x t i*(z (t,Sum.inr (Sum.inl (left j)))*Cc p x t (right k)) +
    A p x t i*(B p x t (left j)*z (t,Sum.inr (Sum.inr (right k)))))).symm

end CriticalTensor

namespace CriticalTensor

/- Independent crossed blocks on complementary first-axis subspaces may be combined. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma cross_add {a b h n m : ℕ} (hl : Cross a h n) (hr : Cross b h m) : Cross (a+b) h (n+m) := by
  classical
  obtain ⟨xl,ul,yl,zl,hl⟩ := hl
  obtain ⟨xr,ur,yr,zr,hr⟩ := hr
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let p : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let first (f : Fin n → Fin a → ℂ) (g : Fin m → Fin b → ℂ) (t : Fin (n+m)) (i : Fin (a+b)) : ℂ :=
    (p.symm t).elim (fun s => (e.symm i).elim (f s) 0) (fun s => (e.symm i).elim 0 (g s))
  let second (f : Fin n → Fin h → ℂ) (g : Fin m → Fin h → ℂ) (t : Fin (n+m)) := (p.symm t).elim f g
  refine ⟨first xl xr,first ul ur,second yl yr,second zl zr,?_⟩
  intro T
  obtain ⟨v₁,w₁,h₁⟩ := hl (fun i => T (e (.inl i)))
  obtain ⟨v₂,w₂,h₂⟩ := hr (fun i => T (e (.inr i)))
  refine ⟨second v₁ v₂,second w₁ w₂,?_⟩
  intro i j k
  obtain ⟨s,rfl⟩ := e.surjective i
  let term (t : Fin (n+m)) := first ul ur t (e s)*(second v₁ v₂ t j*second zl zr t k) +
    first xl xr t (e s)*(second yl yr t j*second w₁ w₂ t k)
  change T (e s) j k = ∑ t,term t
  rw [← p.sum_comp term,Fintype.sum_sum_type]
  cases s with
  | inl i => simpa [term,first,second] using h₁ i j k
  | inr i => simpa [term,first,second] using h₂ i j k

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private lemma cross_small_two : Cross 2 2 2 := by
  let q (t j : Fin 2) : ℂ := if t=j then 1 else 0
  refine ⟨fun _ i => if i=0 then 1 else 0,fun _ i => if i=1 then 1 else 0,q,q,?_⟩
  intro T
  refine ⟨fun t j => T 1 j t,fun t k => T 0 t k,?_⟩
  intro i j k
  fin_cases i <;> simp [q,ite_mul,mul_ite,Finset.sum_ite_eq']

/- The two crossed groups on three first coordinates give a unimodular twelve-by-twelve matrix. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private lemma cross_small_three : Cross 3 2 3 := by
  let x₁ : Fin 3 → Fin 3 → ℂ := ![![1,0,0],![0,1,0],![0,0,1]]
  let x₂ : Fin 3 → Fin 3 → ℂ := ![![1,0,1],![0,1,1],![1,1,1]]
  let b : Fin 3 → Fin 2 → ℂ := ![![1,0],![0,1],![1,1]]
  refine ⟨x₁,x₂,b,b,?_⟩
  intro T
  let v : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 1 0 - T 1 0 0 + T 2 0 0 - T 2 1 0, T 0 1 0 - T 0 1 1],
    ![-T 1 0 0 + T 1 0 1, -T 0 1 1 + T 1 0 1 - T 2 0 1 + T 2 1 1],
    ![T 1 0 0, T 0 1 1]]
  let w : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 0 0 - T 0 1 0 - T 2 0 0 + T 2 1 0, T 0 0 1 - T 1 0 0],
    ![-T 0 1 1 + T 1 1 0, -T 1 0 1 + T 1 1 1 + T 2 0 1 - T 2 1 1],
    ![-T 0 1 0 + T 2 1 0, -T 1 0 1 + T 2 0 1]]
  refine ⟨v,w,?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_three,Matrix.cons_val_two,x₁,x₂,b,v,w] <;> ring_nf <;> rfl

/- At width two, two groups with one point per first coordinate span all crossed rows. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma cross_width_two (a : ℕ) (ha : 2 ≤ a) : Cross a 2 a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h₂ : a=2
    · simpa [h₂] using cross_small_two
    by_cases h₃ : a=3
    · simpa [h₃] using cross_small_three
    have hsmall : Cross (a-2) 2 (a-2) := ih (a-2) (by omega) (by omega)
    simpa only [show a-2+2=a by omega] using cross_add hsmall cross_small_two

end CriticalTensor
end

/-! Removing the original central block from the graded tangent argument.
The underlying matrix construction, polynomial intersection and graded
surjectivity lemmas are by @mattdorman (#13485). The relative theorem and
its application to smaller border certificates are by @xlh1551. -/
namespace TensorBorderPropagation
open CriticalTensor CriticalTensor.RectGrowth MvPolynomial

/- A single parameter choice hits every prescribed entry outside the central
box, assuming only a border and a crossing certificate. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem relative_common (p : Dimensions) (G : Type) [Fintype G] [DecidableEq G]
    (hr : RectBorder p.a p.d p.e p.h p.base p.extra) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, ∀ T : RR p G → ℂ, ∃ z : CC p G → ℂ,
      ∀ i j k, (j.isRight=true ∨ k.isRight=true) →
        (actual p x).mulVec z (i,j,k) = T (i,j,k) := by
  classical
  let S := G ⊕ Pair G
  let M (s : S) := block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) (.inr s)
  have openSet (s : S) : ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    have each : ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr s)).mulVec := by
      rcases s with g|q
      · exact border_rank p g hr
      · exact cross_rank p q hc
    obtain ⟨x,h⟩ := each
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  let I := Σ s : S, Row p (.inr s)
  let J := Σ s : S, Col p (.inr s)
  let rows (r : I) := row p (.inr r.1) r.2
  let cols (c : J) := col p (.inr c.1) c.2
  let N : Matrix I J ℂ := fun r c => tangent p x (rows r) (cols c)
  have onto : Function.Surjective N.mulVec := by
    apply graded_surjective (fun r => r.1) (fun c => c.1) (fun s => lev (.inr s)) N
    · rintro ⟨s,i⟩ ⟨t,j⟩ h hl
      exact off p x (.inr s) (.inr t) (fun eq => h (Sum.inr.inj eq)) hl i j
    · intro s
      apply cover_matrix _ (block p x (.inr s)) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · simpa only [M,block_eval] using hx s
  let A : Matrix I (CC p G) ℂ := fun i j => tangent p x (rows i) j
  have hA : Function.Surjective A.mulVec := cover_matrix A N id cols Function.surjective_id (fun _ _ => rfl) onto
  refine ⟨x,fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (fun i => T (rows i))
  refine ⟨z,fun i j k h => ?_⟩
  obtain ⟨⟨s,r⟩,eq⟩ := row_surj p (i,j,k)
  cases s with
  | inl u =>
    obtain ⟨i',j',k'⟩ := r
    change (i',Sum.inl j',Sum.inl k') = (i,j,k) at eq
    cases eq
    simp at h
  | inr s =>
    have here := congrFun hz (⟨s,r⟩ : I)
    change (actual p x).mulVec z (row p (.inr s) r) = T (row p (.inr s) r) at here
    change row p (.inr s) r = (i,j,k) at eq
    rwa [eq] at here

end TensorBorderPropagation

namespace TensorBorderPropagation
open CriticalTensor CriticalTensor.RectGrowth

/- Make the fresh group the left summand and fold the earlier group into
the old axes. Bool labels true and false distinguish the two width-h groups. -/
private def mark {α β : Type} : β ⊕ (α ⊕ β) ≃ α ⊕ (Bool × β) where
  toFun
    | .inl j => .inr (true,j)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (false,j)
  invFun
    | .inl i => .inr (.inl i)
    | .inr (true,j) => .inl j
    | .inr (false,j) => .inr (.inr j)
  left_inv := by rintro (j|i|j) <;> rfl
  right_inv := by rintro (i|⟨b,j⟩); rfl; cases b <;> rfl

private def joinAxes (n h : ℕ) : Fin h ⊕ Fin (n+h) ≃ Fin n ⊕ (Bool × Fin h) :=
  ((Equiv.refl (Fin h)).sumCongr finSumFinEquiv.symm).trans mark

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem old_tail {p : Dimensions} {n : ℕ} (v : Fin p.base → Fin n → ℂ)
    (w : Bool → Fin p.extra → LocalAxis p n → ℂ) (t : Fin (p.base+p.extra)) (j : Fin p.h) :
    tail p v w (joinAxes p.base p.extra (.inr t)) (joinAxes n p.h (.inl j)) = 0 := by
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective t
  cases s <;> simp [joinAxes,mark,tail]

/- A width-h rectangular border and a full-rank crossing propagate to a new
border. No spanning hypothesis on the original central tensor is needed. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem border_step (p : Dimensions)
    (hr : RectBorder p.a p.d p.e p.h p.base p.extra) (hc : Cross p.a p.h p.extra) :
    RectBorder p.a (p.d+p.h) (p.e+p.h) p.h (p.base+p.extra) p.extra := by
  classical
  let F := joinAxes p.base p.extra
  let J := joinAxes p.d p.h
  let K := joinAxes p.e p.h
  obtain ⟨x,hx⟩ := relative_common p Bool hr hc
  let a := A p x
  let b := B p x
  let c := Cc p x
  have b0 (t : Fin (p.base+p.extra)) (j : Fin p.h) : b (F (.inr t)) (J (.inl j))=0 :=
    old_tail _ _ t j
  have c0 (t : Fin (p.base+p.extra)) (k : Fin p.h) : c (F (.inr t)) (K (.inl k))=0 :=
    old_tail _ _ t k
  refine ⟨fun t => a (F (.inl t)), fun t j => b (F (.inl t)) (J j), fun t k => c (F (.inl t)) (K k),
    fun t => a (F (.inr t)),fun t j => b (F (.inr t)) (J (.inr j)),
    fun t k => c (F (.inr t)) (K (.inr k)), ?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx (fun r => T r.1 (J.symm r.2.1) (K.symm r.2.2))
  refine ⟨fun t i => z (F (.inl t),.inl i),fun t j => z (F (.inl t),.inr (.inl (J j))),
    fun t k => z (F (.inl t),.inr (.inr (K k))),
    fun t j => z (F (.inr t),.inr (.inl (J (.inl j)))),
    fun t k => z (F (.inr t),.inr (.inr (K (.inl k)))), ?_⟩
  intro i j k boundary
  have outside : (J j).isRight=true ∨ (K k).isRight=true := by
    rcases j with j|j <;> rcases k with k|k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at boundary
  let one (s : Pt p Bool) := z (s,.inl i)*(b s (J j)*c s (K k)) +
      a s i*(z (s,.inr (.inl (J j)))*c s (K k)) + a s i*(b s (J j)*z (s,.inr (.inr (K k))))
  have hit := (hz i (J j) (K k) outside).symm
  simp only [Equiv.symm_apply_apply] at hit
  rw [action] at hit
  change T i j k = ∑ s, one s at hit
  rw [hit,← F.sum_comp one,Fintype.sum_sum_type]
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl
  intro t _
  rcases j with j|j <;> rcases k with k|k <;>
    simp_all only [one,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,zero_add,add_zero,Sum.isLeft_inr,Bool.false_eq_true,or_self]

end TensorBorderPropagation

namespace TensorBorderPropagation
open CriticalTensor RectGrowth

/- Adding zero old points preserves a border certificate. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem border_mono {a b c h r s n : ℕ} (le : r ≤ n) (w : RectBorder a b c h r s) :
    RectBorder a b c h n s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨X,Y,Z,x,y,z,hit⟩ := w
  let pad {q : ℕ} (f : Fin r → Fin q → ℂ) : Fin (r+d) → Fin q → ℂ :=
    Fin.addCases f (fun _ _ => 0)
  refine ⟨X,Y,Z,pad x,pad y,pad z,?_⟩
  intro T
  obtain ⟨U,V,W,v,w,eq⟩ := hit T
  refine ⟨U,V,W,pad v,pad w,?_⟩
  intro i j k hk
  rw [eq i j k hk,Fin.sum_univ_add]
  cases j <;> cases k <;> simp [pad]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem border_steps {a b c h r s : ℕ} (w : RectBorder a b c h r s)
    (cross : Cross a h s) (t : ℕ) : RectBorder a (b+h*t) (c+h*t) h (r+s*t) s := by
  induction t with
  | zero => simpa using w
  | succ t ih =>
    have next := border_step (⟨a,b+h*t,c+h*t,h,r+s*t,s⟩ : Dimensions) ih cross
    simpa only [Nat.mul_succ,Nat.add_assoc] using next

/- Two small borders alone prove the registered six-slice propagation
implication. Neither small central box needs to span at its given count. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem six_propagation_of_small
    (even : RectBorder 6 2 3 2 2 6) (odd : RectBorder 6 3 4 2 5 6)
    {m r : ℕ} (hm : 2 ≤ m) (hr : 3*m-4 ≤ r) (seed : Spans 6 m (m+1) r) :
    Spans 6 (m+2) (m+2+1) (r+6) := by
  have cross := cross_width_two 6 (by decide)
  have border : RectBorder 6 m (m+1) 2 (3*m-4) 6 := by
    by_cases par : m%2=0
    · obtain ⟨t,rt⟩ : ∃ t, m=2+2*t := ⟨(m-2)/2,by omega⟩
      simpa only [← rt,show 3+2*t=m+1 by omega,show 2+6*t=3*m-4 by omega] using border_steps even cross t
    · obtain ⟨t,rt⟩ : ∃ t, m=3+2*t := ⟨(m-3)/2,by omega⟩
      simpa only [← rt,show 4+2*t=m+1 by omega,show 5+6*t=3*m-4 by omega] using border_steps odd cross t
  simpa only [Nat.mul_one,show m+1+2=m+2+1 by omega] using
    grow_rect 6 m (m+1) 2 r 6 1 seed (border_mono hr border) cross

end TensorBorderPropagation

/-! Certify a right-inverse product over a prime field using one exact integer
identity per output row. Bounds on the digits ensure that comparison of
packed integer words certifies every coefficient of the inverse identity. -/

namespace TensorRadix
open Finset Matrix Function
open scoped BigOperators

def pack (B : ℕ) {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, v i * B^(i:ℕ)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem pack_succ (B : ℕ) {n : ℕ} (v : Fin (n+1) → ℕ) :
    pack B v = v 0 + B*pack B (fun i => v i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem pack_inj {B n : ℕ} (hB : 0 < B) {v w : Fin n → ℕ}
    (hv : ∀ i, v i < B) (hw : ∀ i, w i < B) (h : pack B v=pack B w) : v=w := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [pack_succ,pack_succ] at h
    have h0 := congrArg (· % B) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hv 0),Nat.mod_eq_of_lt (hw 0)] at h0
    have rest : pack B (fun i => v i.succ) = pack B (fun i => w i.succ) := by
      apply Nat.eq_of_mul_eq_mul_left hB
      omega
    have tails := ih (fun i => hv i.succ) (fun i => hw i.succ) rest
    funext i
    exact Fin.cases h0 (fun j => congrFun tails j) i

/- The word has at most n digits, each strictly less than L, in base B. -/
def smallDigits (B L : ℕ) : (n w : ℕ) → Bool
  | 0,w => w==0
  | n+1,w => decide (w % B < L) && smallDigits B L n (w / B)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem unpack_of_check (B L n w : ℕ) (h : smallDigits B L n w = true) :
    ∃ v : Fin n → ℕ, (∀ i, v i < L) ∧ pack B v = w := by
  induction n generalizing w with
  | zero =>
    have hw : w=0 := by simpa [smallDigits] using h
    exact ⟨Fin.elim0,(fun i => i.elim0),by simp [pack,hw]⟩
  | succ n ih =>
    simp only [smallDigits, Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨v,hv,eq⟩ := ih _ h.2
    refine ⟨Fin.cons (w%B) v,Fin.forall_fin_succ.mpr ⟨h.1,hv⟩,?_⟩
    rw [pack_succ]
    simpa [eq] using Nat.mod_add_div w B

/- The exact packed product and the digit bounds exhibit a modular right inverse. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem packed_right_inverse {J : Type*} [Fintype J] (p B n : ℕ) (hB : 0<B)
    (L Q : ℕ) (A : Matrix (Fin n) J ℕ) (words : J → ℕ) (quotients : Fin n → ℕ)
    (digits : ∀ j, smallDigits B L n (words j) = true)
    (qd : ∀ i, smallDigits B Q n (quotients i) = true)
    (bounds : ∀ i, (∑ j, A i j)*L < B) (rq : p*Q+1 < B)
    (cert : ∀ i, ∑ j, A i j*words j = B^(i:ℕ) + p*quotients i) :
    ∃ V : Matrix J (Fin n) (ZMod p), A.map (Nat.castRingHom (ZMod p)) * V = 1 := by
  classical
  choose D hD wd using fun j => unpack_of_check B L n (words j) (digits j)
  choose Z hZ qz using fun i => unpack_of_check B Q n (quotients i) (qd i)
  refine ⟨fun j k => (D j k : ZMod p),?_⟩
  ext i k
  let left (q : Fin n) := ∑ j, A i j*D j q
  let right (q : Fin n) := (if i=q then 1 else 0) + p*Z i q
  have hl (q : Fin n) : left q < B := by
    apply lt_of_le_of_lt _ (bounds i)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hD j q).le
  have hr (q : Fin n) : right q < B := by
    dsimp [right]
    have hz := Nat.mul_le_mul_left p (hZ i q).le
    split <;> omega
  have leq : pack B left = ∑ j, A i j*words j := by
    simp only [pack,left,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← wd j,pack,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have req : pack B right = B^(i:ℕ) + p*quotients i := by
    rw [← qz i]
    simp [pack,right,add_mul,ite_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have same := congrFun (pack_inj hB hl hr (leq.trans ((cert i).trans req.symm))) k
  change (∑ j, A i j*D j k) = (if i=k then 1 else 0)+p*Z i k at same
  have modp := congrArg (fun x : ℕ => (x:ZMod p)) same
  change (∑ j, (A i j : ZMod p)*(D j k : ZMod p)) = if i=k then 1 else 0
  simpa [Matrix.map_apply, apply_ite] using modp

end TensorRadix

namespace TensorRadix
open Matrix Function

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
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

end TensorRadix

namespace TensorRectangularBorder
open Function Matrix
open scoped BigOperators

/- Natural coefficients of the extra points and the old points. -/
structure Points where
  X : ℕ → ℕ → ℕ
  Y : ℕ → ℕ → ℕ
  Z : ℕ → ℕ → ℕ
  x : ℕ → ℕ → ℕ
  y : ℕ → ℕ → ℕ
  z : ℕ → ℕ → ℕ

def pointWidth (d m n : ℕ) := (d+1)+(m+2)+(n+2)
def nCols (d m n r : ℕ) := (d+1)*pointWidth d m n+4*r
def nRows (d m n : ℕ) := (d+1)*(2*m+2*n+4)
def column (d m n r c : ℕ) : Fin (nCols d m n r) :=
  ⟨c % nCols d m n r, Nat.mod_lt _ (by unfold nCols pointWidth; positivity)⟩
def baseOff (d m n t : ℕ) := (d+1)*pointWidth d m n+4*t

def extraTerms (D : Points) (d m n r i j k t : ℕ) : List (Fin (nCols d m n r) × ℕ) :=
  let off := t*pointWidth d m n
  [(column d m n r (off+i), D.Y t j*D.Z t k),
   (column d m n r (off+(d+1)+j), D.X t i*D.Z t k),
   (column d m n r (off+(d+1)+(m+2)+k),D.X t i*D.Y t j)]

def oldTerm (D : Points) (d m n r i j k t : ℕ) : Fin (nCols d m n r) × ℕ :=
  if j<2 ∧ 2 ≤ k then (column d m n r (baseOff d m n t+j),D.x t i*D.z t (k-2))
  else if 2 ≤ j ∧ k<2 then (column d m n r (baseOff d m n t+2+k),D.x t i*D.y t (j-2))
  else (column d m n r 0,0)

def terms (D : Points) (d m n r i j k : ℕ) :=
  (List.ofFn fun t : Fin (d+1) => extraTerms D d m n r i j k t).flatten ++
  List.ofFn fun t : Fin r => oldTerm D d m n r i j k t

def sparseDot {J R : Type*} [Semiring R] (s : List (J × ℕ)) (v : J → R) : R :=
  (s.map fun q => (q.2:R)*v q.1).sum

def coeff {J : Type*} [DecidableEq J] (s : List (J × ℕ)) (j : J) : ℕ :=
  (s.map fun q => if q.1=j then q.2 else 0).sum

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem sparse_eq {J R : Type*} [Fintype J] [DecidableEq J] [Semiring R]
    (s : List (J × ℕ)) (v : J → R) :
    (∑ j, (coeff s j : R)*v j) = sparseDot s v := by
  induction s with
  | nil => simp [coeff,sparseDot]
  | cons q s ih =>
    simp only [coeff,List.map_cons,List.sum_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    change _+(∑ j, (coeff s j:R)*v j) = _
    rw [ih]
    simp [sparseDot,apply_ite,ite_mul]

def decode (m n s : ℕ) : ℕ × ℕ × ℕ :=
  let width := 2*m+2*n+4
  let rem := s%width
  if rem<2*(n+2) then (s/width,rem/(n+2),rem%(n+2))
  else (s/width,2+(rem-2*(n+2))/2,(rem-2*(n+2))%2)

def encode (m n i j k : ℕ) := i*(2*m+2*n+4) +
  if j<2 then j*(n+2)+k else 2*(n+2)+(j-2)*2+k

def atRow (D : Points) (d m n r s : ℕ) :=
  let row := decode m n s
  terms D d m n r row.1 row.2.1 row.2.2

def mat (D : Points) (d m n r : ℕ) : Matrix (Fin (nRows d m n)) (Fin (nCols d m n r)) ℕ :=
  fun i j => coeff (atRow D d m n r i) j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem onto_of_certificate (D : Points) (d m n r : ℕ) (word quot : ℕ → ℕ)
    (digits : ∀ j : Fin (nCols d m n r), TensorRadix.smallDigits 67108864 32 (nRows d m n) (word j) = true)
    (qd : ∀ i : Fin (nRows d m n), TensorRadix.smallDigits 67108864 1048576 (nRows d m n) (quot i) = true)
    (mass : ∀ i : Fin (nRows d m n), sparseDot (atRow D d m n r i) (fun _ => 1: _ → ℕ)*32<67108864)
    (cert : ∀ i : Fin (nRows d m n), sparseDot (atRow D d m n r i) (fun j => word j.val) =
      67108864^i.val+31*quot i) :
    Surjective ((mat D d m n r).map (Nat.castRingHom ℂ)).mulVec := by
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply TensorRadix.complex_of_modular_inverse 31
  refine TensorRadix.packed_right_inverse 31 67108864 (nRows d m n) (by decide) 32 1048576 _
    (fun j => word j.val) (fun i => quot i.val) digits qd ?_ (by decide) ?_
  · intro i
    have eq := sparse_eq (atRow D d m n r i) (fun _ => 1 : _ → ℕ)
    simp only [Nat.cast_id,Nat.mul_one] at eq
    change (∑ j, coeff (atRow D d m n r i) j)*32 < _
    rw [eq]
    exact mass i
  · intro i
    exact (sparse_eq (atRow D d m n r i) (fun j => word j.val)).trans (cert i)

end TensorRectangularBorder

namespace TensorRectangularBorder
open Matrix Function
open scoped BigOperators

def tag {m : ℕ} : Fin 2 ⊕ Fin m → ℕ
  | .inl j => j.val
  | .inr j => 2+j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem tag_eq {m : ℕ} (j : Fin 2 ⊕ Fin m) :
    tag j = (finSumFinEquiv j : Fin (2+m)).val := by
  cases j <;> rfl

def untag (m j : ℕ) : Fin 2 ⊕ Fin m :=
  finSumFinEquiv.symm ⟨j%(2+m), Nat.mod_lt _ (by omega)⟩

@[simp] theorem untag_tag {m : ℕ} (j : Fin 2 ⊕ Fin m) : untag m (tag j) = j := by
  unfold untag
  rw [tag_eq]
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (finSumFinEquiv j).isLt)

def idx (d m n i j k : ℕ) : Fin (nRows d m n) :=
  ⟨encode m n i j k % nRows d m n, Nat.mod_lt _ (by unfold nRows; positivity)⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem dot_append {J R : Type*} [Semiring R] (u v : List (J × ℕ)) (f : J → R) :
    sparseDot (u++v) f = sparseDot u f + sparseDot v f := by simp [sparseDot,List.sum_append]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem dot_flatten {J R : Type*} [Semiring R] (u : List (List (J × ℕ))) (f : J → R) :
    sparseDot u.flatten f = (u.map (fun l => sparseDot l f)).sum := by
  induction u with
  | nil => simp [sparseDot]
  | cons l u ih => simp [List.flatten_cons,dot_append,ih]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem dot_terms {R : Type*} [Semiring R] (D : Points) (d m n r i j k : ℕ) (f : Fin (nCols d m n r) → R) :
    sparseDot (terms D d m n r i j k) f =
      (∑ t : Fin (d+1), sparseDot (extraTerms D d m n r i j k t) f) +
      ∑ t : Fin r, ((oldTerm D d m n r i j k t).2:R)*f (oldTerm D d m n r i j k t).1 := by
  rw [terms,dot_append,dot_flatten]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,sparseDot]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem rect_of_onto (D : Points) (d m n r : ℕ)
    (index_ok : ∀ (i : Fin (d+1)) (j : Fin 2 ⊕ Fin m) (k : Fin 2 ⊕ Fin n),
      (j.isLeft=true ∨ k.isLeft=true) →
      decode m n (idx d m n i (tag j) (tag k)) = (i.val,tag j,tag k))
    (onto : Surjective ((mat D d m n r).map (Nat.castRingHom ℂ)).mulVec) :
    CriticalTensor.RectBorder (d+1) m n 2 r (d+1) := by
  refine ⟨fun t i => D.X t i,fun t j => D.Y t (tag j),fun t k => D.Z t (tag k),
    fun t i => D.x t i,fun t j => D.y t j,fun t k => D.z t k,?_⟩
  intro T
  let target (s : Fin (nRows d m n)) :=
    let q := decode m n s
    T ⟨q.1%(d+1),Nat.mod_lt _ (by omega)⟩ (untag m q.2.1) (untag n q.2.2)
  obtain ⟨f,hf⟩ := onto target
  refine ⟨(fun t i => f (column d m n r (t.val*pointWidth d m n+i))),
    (fun t j => f (column d m n r (t.val*pointWidth d m n+(d+1)+tag j))),
    (fun t k => f (column d m n r (t.val*pointWidth d m n+(d+1)+(m+2)+tag k))),
    (fun t j => f (column d m n r (baseOff d m n t+j))),
    (fun t k => f (column d m n r (baseOff d m n t+2+k))),?_⟩
  intro i j k hk
  let s := idx d m n i (tag j) (tag k)
  have dec : decode m n s = (i.val,tag j,tag k) := index_ok i j k hk
  have tar : target s = T i j k := by
    simp only [target,dec,untag_tag]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have out := congrFun hf s
  change (∑ t, ((coeff (atRow D d m n r s) t : ℕ):ℂ)*f t) = target s at out
  rw [sparse_eq,tar] at out
  rw [← out]
  unfold atRow
  rw [dec]
  simp only [dot_terms]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp [sparseDot,extraTerms,Nat.cast_mul,mul_comm,mul_left_comm,add_assoc]
  · apply Finset.sum_congr rfl
    intro t _
    cases j with
    | inl j =>
      cases k with
      | inl k => simp [oldTerm,tag,j.isLt,k.isLt,Nat.not_le_of_gt]
      | inr k => simp [oldTerm,tag,j.isLt,Nat.cast_mul,mul_comm,mul_left_comm]
    | inr j =>
      cases k with
      | inl k =>
        have small : ¬ 2 ≤ k.val := by omega
        simp [oldTerm,tag,k.isLt,small,Nat.cast_mul,mul_comm,mul_left_comm]
      | inr k => simp at hk
end TensorRectangularBorder

namespace ThinSixB2
open TensorRectangularBorder
def newX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x22f779e1
  | 1 => 0x1066a6e0
  | 2 => 0x1988ee78
  | 3 => 0x21869f13
  | 4 => 0x17be0c14
  | 5 => 0x16b0ce22
  | _ => 0

def newY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x945e0
  | 1 => 0x95b58
  | 2 => 0x8efe
  | 3 => 0x1b1a5
  | 4 => 0x745cf
  | 5 => 0xb2d87
  | _ => 0

def newZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x174d871
  | 1 => 0xf10fc8
  | 2 => 0x10e6ddb
  | 3 => 0xa2bfd0
  | 4 => 0x6c50b6
  | 5 => 0x14eac87
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x11ae0eb8
  | 1 => 0x38b09ad2
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x26e
  | 1 => 0x297
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x53bc
  | 1 => 0x17c7
  | _ => 0

def points : Points := ⟨(fun t j => (newX t >>> (5*j))%32),
  (fun t j => (newY t >>> (5*j))%32),
  (fun t j => (newZ t >>> (5*j))%32),
  (fun t j => (oldX t >>> (5*j))%32),
  (fun t j => (oldY t >>> (5*j))%32),
  (fun t j => (oldZ t >>> (5*j))%32)⟩
private def borderWordT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0xc000019000006c00001e00000080000000000024000011000003800000c00000700000080000034000009000000400001a000003c00000d000002800001e000004800000d00000700000180000078000005000006800001d0000008000010000004c00001b0000074000004000005c0000190000070000014000004800001a0000050000013000002c0000010000038000009000006000000500000040000190000004000017000001000000a0000040000014000003c00001b0000068000015000001c00000800000240000030000010000012000005c00001a0000044000001000005400001e000001000000c000004c00001e00000500000070000030000011000005400001b000003c000001
  | 1 => 0x4000003000007800001b0000024000004000007800000d000007800000b000007800000000000200000190000000000014000003c000000000001c000019000000c000006000002c000005000001c00000e000000800000800000000000160000004000008000000c00000e0000078000006000005c00000d000007400001a00000580000140000028000014000000c000005000005c000013000002c0000030000008000018000005c000004000003000000d000006800000f000005c000003000004800000d000003c00000200000180000030000028000017000005400001800000600000030000008000018000001c0000160000050000002000002400000a00000140000110000038000018
  | 2 => 0x8000012000004c000010000005c000016000004800000c00000400000190000000000004000005000001b0000020000019000001800001c0000048000001000006000000d00000180000080000038000006000001000000d000000000001a000001c000002000004c000014000000000000e00000700000140000028000003000002800000600000040000070000064000012000004c000002000002c0000190000030000009000005400001e00000240000160000034000015000003c000008000006000000e000000c0000170000060000017000005000000c0000044000009000003000000c000005c00000400000680000160000034000012000004400000d0000078000007000005c000011
  | 3 => 0x5800001d00000140000130000028000005000003c000002000006000001700000700000160000048000019000000000001e000001400001400000500000110000028000018000004c00000a00000700000060000014000017000000000001b000006c000015000006c0000180000070000016000007000000b0000038000003000000000000c000005c000003000004000001e000000000000e00000080000180000004000015000003c00000d000002c000003000004400000e000001800000a0000044000010000004c000017000001c0000000000000000004000000c000006000002000000f000003c000003000000400001c00000140000160000014000008000005400001a000005c000007
  | 4 => 0x2c00000f0000068000019000002c000004000002c00000d000001400000c0000048000002000004400001000000140000050000038000007000000c00000f0000038000014000001000001a000001800001d00000640000170000040000016000006c000013000005000001800000500000050000038000005000004400001c000001400000f000007400000400000500000080000048000012000000400001d000004800000c0000030000019000004800000700000700000110000070000007000006c000019000003800000a000005c00000e000000400001a000006c00001a00000540000100000068000008000006c0000060000034000018000004c000016000005400000d000006800001a
  | 5 => 0x3c0000120000000000006000006c000005000006c0000170000004000011000002c0000120000048000011000002800001e000003000001900000380000030000030000000000002400000b0000058000007000006c00000b00000080000040000074000012000002c000011000006c0000100000060000004000004c0000030000044000019000003000001e0000024000007000001c000016000002000000e0000030000007000003800000c000001c0000050000000000009000007000001d000001c00000f000000c000016000006400001900000340000000000040000011000003000000300000040000090000054000012000000000000c0000060000002000004400001c0000058000009
  | 6 => 0x10000005c000013000000400001d000000c000007000001c00000b0000078000019000001c00001c000006400001a000001c00000c000004400001c000003c0000180000078000006000006c00000800000780000000000000000009000005800000d00000440000010000044000016000007000001b000006c0000080000024000011000000400001e0000054000010000001000001c000000400000a0000020000018000004000001d000004000000900000000000100000054000006000002000000a000005800001a000004800001000000400000120000000000002000005000000c000007000001b0000064000005000006400001b000004000001c00000780000000000064000013
  | 7 => 0x600000020000044000001000003000000a000002400001d000003800000a0000000000013000007000001700000400000040000038000012000000800000a000002400001e000006400000c0000054000016000007400000400000340000170000010000003000006800000b0000070000007000004c000002000003000001a00000480000180000024000014000002c00000a000003c00000900000140000060000050000009000007400000a000004400000c000003400001e000006c000013000007800001e000000400001b000007000000d000000800001b000002400000100000540000150000060000017000005400000f000005c00001e0000020000006000005c00001d0000058000009
  | 8 => 0x4000001d000002400000000000140000130000074000017000001c00000c0000024000006000000c00001800000500000060000040000017000000800000f0000068000019000007400000d0000070000009000002c000017000005800000000000200000140000058000016000006800000c0000004000012000002800000b0000044000016000006000001d000006c0000160000060000010000001000001e0000050000003000003c00001d00000180000190000004000009000006800000e000000400000e0000014000019000005000000e0000060000011000001400000d000006c00000700000400000030000050000004000003c000004000006c00000e000001c0000170000034000019
  | 9 => 0x0
  | 10 => 0x64000017000004000001e00000780000070000074000014000007000000d0000048000017000000000001b0000038000017000007400000f000002400001300000280000060000058000004000003400001e000001c00001a000005000001500000180000030000054000009000002c00000e0000030000005000002800001b000004c0000000000030000001000004c00000c000003c0000070000008000002000002c000003000000c00000c000003400000400000340000030000004000009000002800001b00000500000190000014000000000007800000f0000058000005000005000000700000480000010000078000002000005400000000000000000100000010000019000005c00000c
  | 11 => 0x2800001b0000030000019000003000001500000380000080000040000017000000c0000070000054000006000006c0000120000060000005000007800001400000680000080000044000017000007000000200000300000060000018000018000002400000000000240000170000044000009000002c000000000005000000b000001c000017000003c0000160000040000008000000c000004000001400001b000001c00000000000440000000000030000015000003400000e000005800000700000380000150000058000006000007400001d000000000001d00000280000090000014000004000000000001e000003000000c000004800001b0000050000008000001c0000010000030000011
  | 12 => 0x3c00001e000003000001e0000060000012000003400001a0000030000010000005000000600000440000170000040000014000003400000e00000740000090000050000013000003c0000030000020000012000005c00000a000002400001e000000800000500000240000130000048000012000006400001c0000010000004000000c0000080000020000019000005400000c000001000001b000001c00000e0000034000007000004800000b000004c000003000004400001e000001000001b000005800000f0000034000016000002c000011000004000001c000006000001c0000038000016000003400001d0000044000019000007400001a000005c00001100000580000180000030000011
  | 13 => 0x6000001c00000440000110000014000019000006c000002000005000000c0000014000006000000c00001c00000240000150000060000011000002400001400000480000170000020000019000000c000010000001c00001a000000c000018000003800000100000400000070000064000007000000c000012000006c00001b000007400001b0000074000017000002000000b000002400001d000004c00001700000640000040000044000001000003c00001d000004c00001800000500000040000030000011000004800000500000180000010000060000006000006c0000020000020000000000004800001c0000068000003000000c0000140000024000016000001c000012000006c00000a
  | 14 => 0x0
  | 15 => 0x7800000d0000028000010000006000001e0000048000015000005800001e000004000000f000000400000d000002800000a0000074000010000004800001e000006000000f00000780000160000044000017000003c00001d000001400000800000040000150000054000004000001800001400000680000110000034000002000006c00001600000580000170000028000001000006c000000000000c0000130000068000013000001400001c000002800000a0000068000002000002c00000e00000380000160000068000016000002400000a000000000000b000000c00000200000040000090000050000001000005c00001200000280000080000078000008000000800001a0000008000001
  | _ => 0

private def borderWordT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x4000005000006c00000c000005400001700000300000160000048000002000003000000f000002800000100000280000190000018000004000006000000f0000058000007000006800001d000000c00001b000003400000b00000100000100000050000011000007000001e0000074000007000001c000007000005c00000c0000010000007000002c00001100000540000070000044000016000006000000e00000600000070000078000002000003c000007000006c000000000006000000d000006c000011000007800000b000000800000a000004c00000c000004000001a0000018000009000006000001a0000058000002000007400000b00000400000040000014000016000007800001e
  | 1 => 0x64000010000007400001a0000008000015000006400000a000004800001000000180000140000044000010000004000001a000000c000001000002800000f000006c00000e0000068000017000000400000a000004800001c000000400000e00000240000080000024000017000002800001d000002000000a000001c000004000005c0000090000040000017000002c0000050000074000004000001c00000c000004c000015000004c000018000002800001a0000038000012000004c000018000003800001a0000014000011000000000000c00000200000090000018000013000004400001d0000020000005000001400000c000004000001c000002c0000180000010000000000002000000b
  | 2 => 0x24000003000004400000d00000140000100000058000003000000c00000c0000034000012000000c00001400000480000060000018000005000000c00001c000002400001a000004800001100000280000060000004000015000004000001500000140000160000034000000000003c00000e0000044000009000001800001e0000044000012000002000001a0000010000016000006800000c0000078000015000004c000009000002400001a0000054000018000002800001100000580000150000044000010000001c000010000005c0000000000020000002000003c0000030000040000014000000c00001b000004400000a0000030000010000001800000b0000078000013000001000000c
  | 3 => 0x6c0000000000054000001000004c000015000004000001e000007000001c000006400000200000380000000000060000001000001c0000090000034000015000007000001b000005000000a00000680000010000058000009000007400001800000100000010000034000006000000000001e0000070000017000005400001b00000100000050000050000010000000400000b000006c0000050000058000014000007400001100000740000010000060000016000007800000b00000200000130000024000016000006c0000140000008000016000001800000f0000070000012000002c00000c000003400001b00000740000040000028000010000000800001500000380000000000058000007
  | 4 => 0xc00000d0000018000014000000000001e0000070000014000003c000007000000400000900000080000160000048000007000006c0000030000070000010000001c000017000005800001c00000180000150000040000001000007800000b000004800000c000004c0000160000010000017000000800000a0000074000003000000c0000060000060000019000006400001e000001c000017000001800001c0000024000019000005800001d000002c0000070000040000001000002c0000020000018000017000007000000d000006400001c0000004000013000003c00000d0000014000018000007000000b000001800000f000000c000000000005400000d0000038000007000003000000b
  | 5 => 0x3800000d000002800000e000002800000c0000010000004000003c00001e0000070000007000004c0000040000064000013000006000001d000001400000c0000010000003000000400000e000000c00001e00000000000170000078000011000000c00000d000002000000700000300000190000028000014000000800000c000000c000006000004800000c000006c000004000004c00000d000000c00000d00000400000100000038000002000002800000a00000080000020000058000001000003c000010000000400001a0000028000014000006800000600000440000060000014000015000006c00001b000006800000400000080000110000014000010000003c00000d0000014000009
  | 6 => 0x480000170000028000008000000c0000080000014000014000006c000015000001c000019000005c000001000001400001e00000780000020000048000005000002c00000f000005c00000e000007400001a000001c0000040000070000019000007800001700000700000100000024000001000001400000e0000044000018000006000000c000005400001400000080000150000010000019000001400000e000000000001c000004800000600000580000170000024000001000007800001b0000014000007000003000000c000006c000009000007400001b0000074000005000000400000e000004000001a000005800000c000001c0000170000018000008000003000001a000005000001c
  | 7 => 0x4000017000004c000014000005c00001a000000400000900000400000150000078000008000003800000c0000020000003000004000000d000006800000d0000024000019000006800000700000680000080000064000017000001c0000140000060000008000006c00001a00000380000130000000000019000000000000a000000400001c000004000001e000005c000019000002400000100000700000170000014000016000000800001c00000040000140000044000006000004c0000070000064000013000004000000a000004400001b000002800001000000040000000000028000017000006800001e000006400001100000740000070000058000008000001400000f0000068000000
  | 8 => 0x0
  | 9 => 0x10000003000003000000f00000440000150000018000001000006800000a00000240000190000034000014000001800000c0000060000000000002c000018000005000001e00000040000120000068000004000006800001e000003400000f0000024000008000000400001900000640000060000048000008000001800000f000006000001b0000030000012000006800000400000180000050000068000013000000800001d000003400000c00000000000080000004000010000001400000500000580000120000020000007000003400001d0000038000015000004000000b0000054000004000002c00000f00000380000010000058000017000002800001e000000800001b0000030000002
  | 10 => 0x1000000c000005000000c000007400000f000006800000a0000008000006000005c0000080000078000008000002c00000f000002c0000020000028000013000002c00000200000000000100000044000007000007800000c0000008000012000001400000b000003c000011000006c0000110000000000019000003800000e000005c00001a0000014000015000002000001b00000100000010000034000002000005800000c000004c000010000005800000100000540000020000044000012000005c000015000004c000018000003c00001000000140000110000018000012000006c0000050000040000012000003c000018000003800001b000002000001e000006400001b000000800000b
  | 11 => 0x3400000c000004c0000060000054000006000007400001900000680000150000038000017000005400001e000006000001e000002c00001d0000060000000000005c0000070000050000018000005c000005000005800000e00000580000150000010000000000001c00000e000000400000d0000060000013000005c00001c000004800000d000001000000d000005800000f000006800001a000007400001b000005c00000900000100000170000014000004000007000000b000005800000b000005c000011000006c00001b000004c00001b000000000001300000240000050000020000019000000000001b00000340000000000030000002000002800000600000440000010000058000004
  | 12 => 0x1c000018000000c0000150000024000007000002000001500000100000160000008000018000000400001d0000050000001000000c000007000003c00001600000000000180000050000008000004c0000120000028000011000006800001e000001c00001100000740000140000068000011000004c000008000004800000f0000074000000000001000001200000040000120000048000012000007000001d0000024000004000005c000012000005c00000000000680000080000030000018000001800000a00000640000030000008000007000002000001c0000078000018000003c0000040000028000015000003000000700000540000160000064000009000007800001a000003c00001c
  | 13 => 0x0
  | 14 => 0x580000120000078000019000005400001c000003800001800000480000060000000000010000000400001c000003c00000c00000740000190000020000018000004000000300000600000190000040000014000006800000d000000000000e0000058000002000004c000005000001c00000a0000030000002000005400001a000004c000018000003c00000500000500000060000010000008000001c0000050000074000003000006000001400000540000130000030000017000004000000b000002000001000000640000010000010000006000004000000f0000048000011000006c000000000006400001000000240000090000044000003000000000000f00000440000060000078000004
  | 15 => 0x18000002000004c00001e000004c00001b0000030000011000006000000e0000050000011000003c000018000002800000c000002400001c0000014000000000006c00000c0000020000001000001c000016000004c0000010000060000004000003400001a0000040000006000003000001e000000800000e000005c0000190000014000004000002800001700000440000140000028000015000003800001d0000028000004000002c000009000001400000a0000014000006000004c00000d000003000000e000007400000b0000060000001000004c00000b0000038000009000003c0000010000018000014000003800000c000002c00000400000300000180000004000008000004c000008
  | _ => 0

private def borderWordT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x5400001c0000024000017000000c00001a000001c00000f000001000001e00000200000000000054000001000003000001300000500000000000018000010000002c00000e000007800001a000000000000f000006800000e0000004000011000000400001000000200000010000058000007000001000000d0000024000016000000400001d0000068000004000005800000d0000068000016000004400001e0000038000019000004c00000e0000014000002000002c00001a000004000001700000680000100000024000001000003800000500000400000040000024000008000003c00001a000003000000f000000c000010000000c00000f00000680000010000004000008000006c000017
  | 1 => 0x6400001e00000300000140000074000011000002000000b00000040000090000034000001000004c00000f000004c00001e000004400001b000002800001b0000004000010000001800001d0000078000000000004c0000120000028000004000002c000002000003c0000130000018000001000001800001d000007400000e000001c00001e000005c00001b0000078000017000007400000b0000034000005000001800000b000004800000400000000000130000020000009000005c00000700000240000150000048000015000006000000a0000008000017000003000000f0000038000017000000000001100000080000070000010000012000006400001e000002800001d0000028000013
  | 2 => 0x18000012000002c0000050000000000010000007400001c000001400000a00000000000020000008000001000003c00000a00000180000120000044000014000004000001e000007000001a000004c000003000002000001e000006800001e0000014000000000004400000700000000000050000060000005000000400000b0000040000015000006c00001d00000680000190000000000005000002800000b000000c00000a00000280000060000060000015000005c0000060000018000012000005c00001e000000800000d000002800001100000100000000000024000000000007000001b000004400000100000780000010000058000013000006000001a000000c0000000000020000011
  | 3 => 0x3000000d0000040000017000000c0000070000054000001000003800001a0000004000009000004400000e000003000000d0000018000018000006400001a000001c00001400000380000110000028000015000000c00000c000007800000c00000380000160000034000016000004400000b0000054000005000003c0000090000078000019000002800000d000001000001b00000180000170000024000007000004800001800000640000060000030000011000006000000b0000048000017000006c00000a000003c000002000005800000700000000000170000018000019000003c00001a000003800001000000400000110000038000016000005800000f000003400000d000005000001e
  | 4 => 0x3000000c0000078000005000006c00001d00000140000100000008000019000004400001700000600000090000060000004000003000000b000004c0000130000060000012000004000000f0000030000009000001c00001d00000300000040000008000004000001c00000100000440000150000070000010000004800000800000100000060000060000002000000000000f000002c0000180000008000014000001800001d0000040000006000005c00001800000680000000000034000001000002800000a0000014000001000002c000018000006400001e00000480000070000034000002000003400000c000002c00000c000004c0000000000060000011000000800000c000001c00001a
  | 5 => 0x6c0000090000020000017000007400001600000440000070000068000008000001000000c0000038000009000001c000014000005c000004000001000001700000100000010000074000007000003c000012000006c000018000001000001600000380000110000008000004000005400001d000002400000f0000030000015000000000001b0000058000017000005800000a00000080000050000000000007000002400000d000004c000002000002800001c000006400000d000003c00001000000200000180000058000010000007000000800000440000040000004000012000000c00001d00000000000120000038000011000004c000014000001c000017000006400000f0000038000002
  | 6 => 0x6000000f000001000000d000004400000600000600000150000048000017000006c00001200000280000190000010000013000002c000008000000000001d000000c00000c0000038000005000007800000e0000048000011000007400001b00000140000020000048000017000001c00000a000001c0000180000078000017000004c00000d00000140000140000044000019000004c00000c000007400001e000006800001d000002800001e000005400001a000005c00000c000007000001000000280000170000010000005000005800000a0000070000008000006c00001d000004c000015000005000000a0000028000011000001c00001a0000010000013000007800001b0000064000012
  | 7 => 0x0
  | 8 => 0x80000060000034000008000000c000005000002400000d000002c000017000001c0000130000040000009000003800000a0000050000011000001400001400000300000020000014000012000004800001800000640000080000028000000000000c000005000001800000f000002400000e000002000001d000005000001b00000200000150000030000011000002400001e0000004000000000006800000b0000034000016000005800000e000004c00000e000004400000d0000024000008000006400001b0000014000009000001c000009000002c00001500000680000170000068000000000001c00000a0000014000017000004c000008000004c00001e00000500000110000010000012
  | 9 => 0x60000011000007800000a00000600000000000038000013000006c000017000007800000f000004c00001c0000014000004000006800001a00000340000180000030000014000000c000005000005000000100000200000180000004000019000007000001a000002400000f000006400000b000000800001d000000800000800000600000070000008000002000003c000018000003c00000b000002c00001b0000004000017000001800001d000002c00000b000005c0000090000010000010000007400000d0000040000019000003c00001a000001000000e000004c00001a000006400000b000001800001200000740000150000068000006000005000000f0000078000013000001400000a
  | 10 => 0x2000000b000002800001b000005400001b000004c00000e000000800001e00000080000120000014000005000006c000012000003800000d00000080000060000034000004000002c00001b000005000000d000006c000000000006c000012000000400000300000640000050000024000013000004c00001b000006400000a000005c0000050000058000004000003c00000d000007400001e000007800000e000002800001b00000780000190000010000015000006800000f0000040000003000006c00001c000006800001a00000600000020000008000009000000000001b000001c000010000001c000004000000c00000e000004c00001e0000010000002000004800001a000004c00000d
  | 11 => 0x6000001c0000078000007000005400000c00000340000040000024000010000003000000f000006c00001a00000580000010000000000004000002000000e0000028000008000000800001e000003800001b00000000000180000038000012000005000000c000002c000000000002c000012000005000001000000640000100000064000010000004800000e0000040000008000003c000017000005c0000080000000000001000000c000011000002800000f0000024000010000005c00000a000002800001a0000030000016000001400001300000000000020000018000010000000400001b0000038000004000002400001900000000000170000000000009000004c000012000005c000003
  | 12 => 0x0
  | 13 => 0x7800000700000540000150000020000007000001800001100000280000170000034000013000003000000100000280000180000064000006000004c00001d0000048000016000007000001a000000400001600000480000050000048000018000004400001e000003c0000010000034000017000002400001c000004c0000140000070000006000005c000003000004c00001400000140000040000004000006000005c00001a000006400000e000000800000c000003c000001000003400000300000140000040000054000008000006000001b000002400000a000004800000e000005c00001e0000024000016000003000001b00000000000040000058000014000001000000c000005c000017
  | 14 => 0x4800001b0000044000000000005c000007000004c000001000000000001a000002800000e000001c00000d0000050000001000005c0000180000024000013000000800001b0000070000014000003c00001200000600000050000058000000000007400000000000700000080000074000009000005400001800000200000070000070000013000007400001c000004c0000080000004000000000004c0000090000020000007000006c00000b00000300000050000040000014000002c000001000006800000a000005000000b00000500000160000014000002000000c00001e000003400001000000380000170000068000010000003800001e00000180000070000024000010000004c000018
  | 15 => 0x40000012000003c000015000003c000009000000400000c000002000001b000002800001d000002800000d000000800001900000700000070000070000000000001800000800000700000150000014000004000000c0000150000074000017000001c000006000001c00001c0000028000013000001400001b0000070000002000004000000a0000028000008000004c000015000001c000006000005800001300000780000060000018000019000000400001e0000028000019000004400001b00000140000010000004000019000005c000012000006800001e00000440000010000034000008000002c000006000006c0000040000020000002000003c00001a00000080000020000030000016
  | _ => 0

private def borderWordT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0xc00001d000002800001a000004000000400000280000020000044000003000002000001d0000000000002000001c0000100000044000015000006c00000f000002000000e0000044000016000003000000e000004c00001c000003c000018000003800000e000007400001e000003c00001000000140000000000058000001000005400000d000002c00000c0000078000007000001000001b0000034000000000004c000006000005c0000140000058000013000001800000f00000200000100000070000002000006c00000d000007400000c000001000000a000004c00000700000480000180000068000006000005000001c000001c0000130000060000008000005c000008000003400001a
  | 1 => 0x28000016000005800001c00000440000120000000000012000002c0000020000050000016000005800001b000004c000006000005000000d000001000000300000140000050000050000003000000c000015000004c000015000006c00000f0000024000014000002c000010000002c00001700000480000080000010000008000006800000f000003c00001b000006000000b0000070000018000004000001a000001400000b000007800001b000000400001b0000038000016000004c000003000002400001800000080000160000070000003000002000000f00000640000090000048000000000005800000b00000280000130000014000001000005c000015000003c0000060000000000019
  | 2 => 0x600000190000040000001000005c00000c00000380000170000014000018000005800001e0000078000011000005400000c000005400000c000003c000014000004c000000000002800000d0000048000009000004000000e000007000001c0000034000016000003c00000b0000054000019000000c0000060000074000001000004000001900000180000190000058000007000006000000100000180000030000064000016000005c0000180000028000001000006000000a000002c000008000003800001a000000400001300000740000110000004000000000006800000b0000020000010000006c00000f000002c000007000002c000003000005000000e000006c0000090000078000004
  | 3 => 0x34000015000001c000009000004c00000e000006c00001c00000380000110000064000000000005800001400000080000040000008000019000006800000a000000000000b0000020000008000006000000b0000028000014000001000000e000003400001e000001400001e000005000001d000002c00001e000004000001b000001c00000e0000050000018000003400000b00000580000120000040000005000005000001c000004c00000700000000000190000018000009000004c00000f000003400000400000180000120000050000006000002c00000700000400000050000008000006000001000000b00000140000120000060000011000005800001b0000054000010000001c00001a
  | 4 => 0x48000008000007800001a000000000001d00000240000000000044000014000001800001d000004c00001c000004800001100000000000120000074000003000007800001c0000004000010000002000001a0000014000000000001c00000a0000000000006000003400000f0000018000004000002c00000300000580000150000018000016000000c000012000004000001a000002c0000100000018000002000005000001d000007000000d00000600000110000078000000000003000000c0000030000018000000400000f00000640000180000078000013000001c00001a0000054000018000001000001300000500000180000044000008000001400001500000180000110000030000019
  | 5 => 0x800001000000540000070000038000015000005400001e0000060000018000005c0000160000060000010000002000001c000002c00001e000001c00000b000002000001300000180000190000058000016000005c00001c00000080000020000010000017000004c00000d00000780000160000060000008000002000000e00000380000160000058000018000006000000500000580000080000020000001000003c00001600000380000010000058000007000005400000f000004400001d00000300000180000014000007000001c000017000005400001c000005c000001000006800001e0000004000004000002000001d000007000000800000640000090000040000005000003400000b
  | 6 => 0x0
  | 7 => 0x2c00001d000001800001c000001000001e000001800000d000007800001a000002400000100000380000120000044000008000005800001100000600000110000050000000000003000000700000580000020000024000012000001c00000c000002400001e000002c00000e000006c0000090000000000015000004800001a000003000001100000440000170000064000007000006000000c0000008000019000002400000d0000070000017000005800001e000001c00001b000001800001b000003000000a000006000000a000004000001300000180000040000070000005000002000000e000004000001900000180000110000024000006000003800000b000000000000d000002c000015
  | 8 => 0x100000050000040000001000007400001600000380000010000000000006000006800000c000004c000008000007000001d000005400000b000005c000000000005c000001000004000000000000140000060000024000008000004800001100000740000110000058000009000001400000d000005000001b000004c00000b0000074000009000006c00001d000001400000900000780000100000058000005000001c00001a000000c00001c000003000000e000002000000d000004800001d000007000000f00000100000100000024000019000005800001c000003000001e000006c000016000004c00000a000003800000400000580000190000040000004000006800001e000003000000d
  | 9 => 0x24000017000003800001b000004400000d000006400000e000004c0000160000000000016000003000001c0000044000006000000400001c000004000000400000780000080000024000002000002c00000000000640000130000034000005000004000000800000000000030000008000018000001000001a00000540000010000034000004000003000000a0000064000018000002000000e0000034000019000004400000700000180000150000054000005000005c00001200000340000040000040000008000004000000c000003400001d000003000000a0000028000011000003c00000a00000740000080000038000005000004400000a00000200000110000074000008000004c000018
  | 10 => 0x74000004000001c0000040000064000003000007000001700000080000100000054000008000001800000b000001000000f0000044000011000005c000012000002000001b000002000001e00000340000030000024000005000006800000a000001000001e0000018000001000000800001e000007800000c000001c0000180000024000014000002c00001100000740000010000018000008000007400000d0000020000005000004c00001d000001c0000160000054000009000001400000a00000180000170000078000019000007400000000000140000180000038000007000006000001c000006000001e000005c00000a00000240000090000028000001000002800000b0000018000016
  | 11 => 0x0
  | 12 => 0x64000017000007400001200000280000150000054000012000002c00000b00000100000080000000000005000002800000c000000c00000e0000070000016000002c000015000000c0000000000014000019000002800001100000240000090000054000009000007400000a000003c000015000001c000017000000c000008000002c00000e000007000000f000006c000016000005400001d000006800000c0000008000018000001c00000f000005c00001800000740000140000000000016000005400000c000000800000700000740000180000000000007000000c00000c000000c0000140000054000002000003000000e0000020000013000001000000c0000034000003000004400001d
  | 13 => 0xc000015000002c0000050000058000014000000c000012000007800000100000740000180000008000019000007400001700000280000150000034000006000002800000800000180000080000060000009000000800000b000006c00001a000007800000f000000c00001d000001400001b0000024000004000006c000013000000400000e000003c000012000005400000d000005800001400000480000150000060000000000007000001700000040000060000018000017000006c00001d000000c00000300000540000120000040000011000001c000014000007800001e000000800000b000002400001000000440000070000054000003000003c00001300000240000070000074000018
  | 14 => 0x40000190000068000001000001c00001c000003c00000c000000800001a000002c0000130000074000017000004c00001b000003c00001c00000000000160000054000009000002800000b000001800001b000006800000200000280000010000018000003000006800001b000005000000d000003800000b0000078000008000000800001c000006800000c000006800001a00000400000110000064000017000002c0000150000078000015000000800001c0000028000018000002800000c0000038000000000006000001d00000580000170000058000000000003c00000a000002400000e000006800000e000001400000b000006000001a0000048000011000005800000c000006800001b
  | 15 => 0x3800001800000040000090000004000000000005c00000b0000004000009000003400000f000004c00000800000540000160000000000012000006c000016000005400001d000005000001e000000c00000300000540000040000048000016000006000000c0000044000002000005c00000c000005800001e000000800001000000400000160000008000005000007800000e00000340000140000010000015000000800001100000580000090000064000009000004800001d0000060000006000007800001e0000058000013000000c000016000005400000a000007000001400000040000030000028000018000004c0000120000028000009000006c00000c0000008000015000003c000014
  | _ => 0

private def borderWordT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x2400000a00000340000050000008000016000003800001e00000580000040000064000004000002000001d000003000000a0000014000005000002c00000e0000004000003000003800000b000002c00000e000001800001b0000028000004000005000000d00000100000100000038000017000003c000014000006c00000a0000010000013000000800001d000002c00000b000005000001d00000740000080000060000004000006800000300000500000150000030000009000006400000c000005400000e000000000001c00000340000120000030000014000005c0000100000058000001000002000000b000002000000300000380000160000024000013000007000000b000004400000b
  | 1 => 0x2800000f00000780000190000028000008000001c000003000006c000017000001c0000020000064000004000000800001a000000800001a000001800000800000600000090000024000017000003400001500000400000170000078000010000002c00001b00000640000060000074000008000007000001d000006c000001000007800001b000003800000d000005c000007000006800001c000001000001b000001400001d000001400000d0000010000013000006000001a0000000000014000007000001a000003000000e000005c000012000000c0000010000058000000000003c0000100000004000016000004c00000b0000060000017000005800001100000140000180000008000018
  | 2 => 0x1000000800000700000050000020000005000001800000e000003c00000b000001c000005000004000001e000000800001c0000044000015000003000001c00000400000160000064000011000004400000100000240000070000040000001000004400000500000000000150000028000014000005400001a00000640000160000010000006000003c000017000000400001b000002400000b0000030000000000000c0000180000038000019000004000001b000007400000a000005c000005000000000001a00000240000010000044000000000004800001b00000600000190000074000018000005c000003000000c000000000003c000019000006000001600000580000130000064000004
  | 3 => 0x28000000000003800000e0000040000004000006c00001e000001c000011000007800000f000001000000f00000340000060000048000007000003c00001d000007400001300000540000070000010000007000006400001a00000700000160000038000016000001c00001e00000240000060000068000014000002800000c0000058000015000006800001e000005c000004000003000001e00000740000060000044000000000005800000a000004400000a000003c000004000003c00000100000340000190000030000018000002800001d000003c000012000004c000007000007000001600000780000080000070000003000001c00001000000300000030000018000014000006400000e
  | 4 => 0x6800000a0000000000016000004c000001000003400001d000004000000a00000600000160000028000018000002c0000160000070000018000003800000e00000600000150000014000007000006400000d000000c0000000000030000006000003000000d000002800000f0000070000003000001000000d000005000000a00000480000190000048000003000004c000018000005400000a000006c0000170000058000014000003400000e0000070000011000005c00000a0000070000003000005c000009000001c000012000003c00001e000005c0000050000018000006000004c000003000001c000010000006800001b000000c000019000000800001e000000c00001b0000030000002
  | 5 => 0x0
  | 6 => 0x24000014000005000001a00000400000090000024000005000004c0000060000078000007000003800001a00000540000150000038000006000006000000e000003c0000090000018000012000003400001d000006000000e0000060000013000004400001a000004800000f000000c000007000007400000f000002400001c0000070000004000004c00000e0000014000018000002c000019000002c000010000001400001e00000300000140000068000014000001800000a000002400001c00000000000000000020000004000002400000100000480000060000060000017000004000000d000004800001d000006800000a000007400001300000640000120000040000009000007800000f
  | 7 => 0x30000016000004000000b000004c00000b00000040000120000034000005000005800001d0000020000016000000800000b0000074000009000004000000700000300000110000018000004000006c000013000003800000400000640000100000020000013000000400000b000004400001b0000024000002000003400001800000180000000000008000007000005c0000120000034000018000004c0000040000050000018000006400001a000004000000f0000038000007000003c000014000002800001a000005c00000d0000038000019000000800000b00000640000040000000000004000007000000800000780000190000038000019000002000001b0000078000006000003c000016
  | 8 => 0x4c00000c00000500000140000000000003000006c00000c000005c00000600000600000140000064000004000002400001a000006c000015000004800001b0000038000001000006c000005000001400000f000006c0000070000064000015000003c000008000001000000c0000004000001000002400000f000004800000a000004800000c000007000001b0000064000010000005400001000000100000170000048000008000001000000800000100000030000038000018000006c00000d000004400000900000500000040000000000009000002c00001700000700000040000024000005000004000000a00000740000010000034000005000000c00000100000040000120000058000012
  | 9 => 0x280000110000018000017000002c00001d000004000000b000002c00001b0000030000005000005c00000e0000028000007000007400000f0000010000006000007000000d000001800000a000004800001c000000800001a000003000000e00000540000130000040000010000005000000d000003000000f0000078000002000006c00000d000003400000e00000580000030000028000003000000400001c0000018000010000005c000012000006c000018000004c00000000000700000140000068000012000003800000d0000054000008000006c00000d000004000000c0000030000013000005400000a000004400000b000007000001c0000058000015000004800001b000003c000010
  | 10 => 0x0
  | 11 => 0x4800001c00000180000170000070000004000004000000200000300000140000014000006000001c000012000001c000001000006800001b000003400000e000002000000a000001400001400000140000090000020000008000000000001d000004c0000060000054000000000000000001b0000064000017000005400001d0000038000011000004000000200000400000170000028000019000002400000b000003000001200000440000040000058000012000004c0000180000028000013000000000001e000004000001a000003000001c000003800000f00000580000190000020000004000006800001d000001800000a000007000000e000005400001a000002400001d000004c000012
  | 12 => 0x5c00000c00000740000100000028000005000007800001e000006400000b0000070000003000001400000f0000030000006000001400000b0000040000004000003c0000040000014000003000006000000a000000c0000070000028000009000005800000c000001c00001b0000050000004000002c0000040000048000011000004000000a00000680000190000064000013000007800001c000003800001800000000000070000014000016000004c00000a0000058000000000004400000e000005c00000c00000000000010000050000006000007800000a000004c0000140000004000016000004c0000170000038000007000005800001a000005c000011000002400001a0000044000005
  | 13 => 0x3c0000190000050000015000002c00000000000400000110000000000010000002c000011000002400001e000004c000014000000000000d000000000000600000080000050000040000002000003c000008000000400001e0000070000012000000c00000e0000058000013000007800001d000004800000f0000038000014000007800001d00000080000040000024000009000005c00001600000780000110000050000006000005c000018000002800000f00000780000020000050000017000007000000d000004000001a000003c0000030000018000003000001000000300000640000000000024000001000001c00001d000007400001700000240000140000060000005000003c00001a
  | 14 => 0xc0000060000070000016000006000001000000740000120000078000003000004400001900000040000170000040000009000006c000018000000000001d0000024000003000000c00000e000006c00000d0000028000018000006c00000b000003c000015000006400000e000004400001c000001400001d0000058000011000005000000c00000400000070000064000011000003000001b0000038000019000005800001b0000000000011000002c0000070000054000001000007000001b000004000001900000240000110000018000017000002c000011000001400000d000007000001b000004800000900000180000140000014000019000002000001500000080000120000034000012
  | 15 => 0x50000058000008000005c000001000005c000003000001800001b000005000001c000003800001d000006c00000f0000074000018000000c00000a000001800000b000000c00001b000005800001e000004400001300000200000020000028000006000004800000d00000540000160000050000001000001c000000000006400001700000740000030000060000011000004000000500000040000000000060000017000000c00001a00000100000060000004000017000004400001300000300000120000060000005000000800000f000001800000a000002400001c0000000000013000003000001700000400000060000034000005000000800001c00000040000140000018000014
  | _ => 0

private def borderWordT0B5 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x400000070000064000008000005800000e0000050000008000000000001a000007400001500000140000120000028000003000007400001b0000078000004000001c00001e000005c00000b00000000000110000054000011000007800000b00000180000060000020000014000000400001c00000340000120000018000017000002000000d000001400000900000740000130000068000013000000c000019000004c000003000004c00000e0000008000008000000c0000090000028000012000004c00000d000001c00001500000400000040000038000015000002400000e000006c000001000002400000e0000038000015000007000001400000600000070000030000013000002c000002
  | 1 => 0x38000002000001000000a000005800000200000400000190000010000002000004400000a000007400000c000004800001b00000340000130000030000015000005000000a000005c000005000001800000c00000300000000000044000006000006000000200000400000030000040000012000000800000d00000780000170000044000010000001c00000b0000048000017000005400000a0000074000011000007400001d00000400000030000004000006000001c0000120000050000008000003000001800000500000090000040000005000006400001b000003800001b0000030000011000006c0000160000060000003000004800000e000000c00001d000004c00000e0000030000001
  | 2 => 0x24000001000007400000200000480000060000074000004000001400000600000180000050000058000003000000c0000060000034000000000003c000010000005c000014000000c0000110000040000001000000000001e000006c00000d0000074000005000005400000a000003800000b00000480000170000010000007000001000001100000680000150000048000001000002c00001b000005400000c0000050000019000001c00000b0000008000019000000000000f0000070000001000004c00001900000440000030000010000003000000800000b0000078000001000006400000000000480000100000044000007000000c00000b000006c0000070000044000008000004c000014
  | 3 => 0xc00001a000004c00000d000005400000a000006c00000e000000c0000030000078000004000005c000003000002800000d000007000001d000000800000a000005c000006000002c00000d0000020000007000006400001e00000540000160000010000003000000000000a0000004000005000002800000c000006c00000700000640000080000020000018000006800001800000380000100000038000003000007800000a000001800001e000003800000b00000280000110000050000012000002400000e000002000000000000780000130000078000003000000400001c000005c00000f000003400000f000004c00001c0000018000019000006c00000d000007400000e0000048000000
  | 4 => 0x0
  | 5 => 0x44000010000000c000008000003c00001000000780000070000020000009000005c000019000006c00000b000001000001e00000400000070000018000003000000800000b0000004000005000007000001c0000018000009000002c0000110000014000015000001800001400000580000030000040000013000005400000d00000700000190000000000015000005c000013000004400000a000001000000d000007400001d000007000000a000001c0000030000028000011000003400000a00000240000180000044000014000002c0000170000028000004000003400000100000100000030000014000019000002c00000e0000044000008000003800001e00000740000160000028000012
  | 6 => 0x60000005000000000001a000004800000a0000010000017000004000001700000480000020000054000002000000800000700000140000000000030000001000006c00000300000500000100000004000017000006c000015000002400000c000000000001d0000030000018000007400000f000005800001c0000020000003000001c00000d0000020000015000006000001d000002c00000d000004400000f000003800000c000000c0000120000040000009000002c000015000005800000100000500000190000040000000000002800001a000002400000e000000800001a0000078000010000002400001d00000480000100000038000010000003c00000d000005800000d0000068000000
  | 7 => 0x3800000f0000070000018000004c000009000004c00000e0000050000005000002c000002000006c00001900000380000040000040000016000003c000004000006c00000e000004000000b0000040000013000005c000001000000800000a0000078000010000004400000100000400000150000034000016000003c0000000000034000010000002400001b000006c00001e000001000000f000003c000006000002c00001d000002800000e0000070000008000004c000018000005c000012000003c00001e000003800001e000005c00001c000005c00001100000100000100000070000008000001c00001e0000040000014000000000001d000002000001e000005c000014000004c00001e
  | 8 => 0x800001b00000180000150000014000009000000800001a000002c000018000007800001b000000c0000010000030000002000001000001c000003c00000f000002400001a000003400001a000001000001a000005800000b0000008000013000006c00001b0000028000009000003800000c000001000000e000001c00000c000000800000b000000c00000d000004400000d000002800000a000007400000b000007800000d000003000000a000005c00001a000004800001d0000070000002000003c000007000003800000f000000800001e00000140000040000024000011000002c00000f000000000000b0000044000015000003000001e000004c000007000003c00000c000001400000b
  | 9 => 0x0
  | 10 => 0x2400001b000001400000700000540000070000044000008000007400000e0000060000009000006000000500000380000180000068000003000005800000e0000044000018000001800000e000006400001e000001400001e0000050000001000004c000019000005400001b000005c0000080000004000016000005400000b000000800000600000780000000000028000002000001400001300000240000190000038000000000000400000a00000700000130000060000005000001400000b000002400000500000480000010000048000010000001000001a000004800000d00000480000180000060000013000001400000c000005000001b000001400000b00000740000120000034000012
  | 11 => 0x18000005000005c0000190000034000000000006c000000000005c000019000003000000e0000034000012000003c00000f000001000000800000080000190000010000000000003400001100000780000070000074000002000007400000b000004800001d0000058000001000003000000c000001c0000020000004000001000005000000e0000014000018000002800001e000006400001300000300000040000054000018000000800001e000006c000012000004c00001000000540000130000004000017000007400000d000006000000c0000048000017000004c0000080000044000013000000800001d000002400001d00000180000090000020000017000005c000010000004000001e
  | 12 => 0x54000018000006c00001c000006400000b0000034000007000003c00001d000001400000a00000540000050000008000018000004000000b000000000000a000002c0000110000060000001000002c00001c000002c000001000000c000011000007800000a000002c00000d000003000000d0000054000017000005800001b000004c0000090000064000018000000000000800000600000180000030000004000002000001b000007800001e000003800001500000000000120000050000017000003000000200000640000040000020000001000002c00001a000000000001c000006400001d000000c000006000002400000200000340000020000038000001000004400000e000004800001e
  | 13 => 0x800001e0000058000013000003c000013000004800000f00000000000020000030000012000007000000c00000700000170000064000003000002c00001c000006c0000060000040000010000004800000c000003c0000030000054000018000004000000f000006400000800000300000150000048000001000007800000400000780000120000028000002000003800000f0000050000003000004400001e00000200000020000040000016000004c000005000006800000c0000044000002000005800001d000001800001d0000074000018000006800000c0000078000013000002800000d000006400001d000001400000f000002400001800000380000100000028000017000002800001a
  | 14 => 0x6800001500000380000120000064000016000003c00001a000001400001b000001c00000a000003800001d0000000000002000006800001d000003c0000100000050000016000000c00000c000000c0000020000028000015000005000001b0000008000010000002c000012000004c00001d000002400000e0000054000014000001800001c000006c000003000000c00000800000040000050000020000001000007000000a000005000000d0000008000003000001c00001d00000500000020000074000013000003800000600000780000130000060000000000003800001a0000008000014000002c00001e000000800000100000000000180000068000004000004800001e0000070000016
  | 15 => 0x1c00001b000004c00001c0000014000014000003000000e000005c000015000002800000d000003c0000000000018000011000002800000b000002c00001a0000010000002000004000000f000000800001a000004400000f0000010000006000000800000300000580000110000004000001000001c000012000000c0000180000040000014000004400000f000001800000f000006c00000e000005000001a000005000000e0000010000006000005c00000d0000068000012000003800001e0000004000001000000800000b000001c00000c000006000000900000280000020000044000018000001400000400000300000170000058000018000000400001900000300000080000030000008
  | _ => 0

private def borderWordT0B6 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x0
  | 1 => 0x0
  | _ => 0

def borderWord (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => borderWordT0B0 i
  | 1 => borderWordT0B1 i
  | 2 => borderWordT0B2 i
  | 3 => borderWordT0B3 i
  | 4 => borderWordT0B4 i
  | 5 => borderWordT0B5 i
  | 6 => borderWordT0B6 i
  | _ => 0

private def quotientT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1b5400074b0002c640007300001f0c0008fb00017f40008a40001a9400081f00015d80006d400018f80008c80001b5c000633000237c0008d00001e78000a9b0001edc00058c0001e2c00085f0001e9000088300021fc0007d8000129400044200018a000050b000188400059100016b800087000020b40009750002390000a39000190c000775000249000068f00016b00008dc00014a00006a900018f00005660001bfc000a5900023b400080a0002520000a3f00024b000064300019f400059c00017700007fa000177800033000018080005a70001c780008c500025a80007cc00024400003d20002118000627000140c0006a60002350000511000211c0009ed0001cb400066a00020740007d9
  | 1 => 0x23ec00072600023600005be000262800078e00019e00009060001e280008760002120000653000161000087b000105c000419000256c00087f0001e980009260001a6c00067e0001b940005f20001f540005f3000170c0008d10000ca4000667000193000086900015700005220001a84000886000197c0008bd00017bc0006770001e940005b20001b2800058200017c40005e30001d9c000573000117400062b0001c6c0009920001860000916000153c00075700021040003c3000162c0005ef0001af40006970001d580006ad00017d000072b0000f9000064b0001adc00057600016f00003de0001a700004f30001f240007850001f9c00049100021f80007880001dac000747000131c0005ff
  | 2 => 0x21700009b90002ce00009500002b08000aea000245800099d0001fdc0009ca00019f400081d0001f2c00084b00022780008cb0002af000098c00022c8000a7b000250000078300023700009a6000249c000914000253c00092a000206400064a0001e340005d800023440006ae0001d4400099300020f4000af90002e3c0008cf0001c400006b9000333400053b0001ea40007600001f14000aab0001cc40007c50002208000995000253c0009060002524000b3c000302c0007b200021840005030001ea00008bc00025f40004a8000237c0006f20001b40000a5c000225800090500022780006f400028c00006d8000148c00060c0002734000901000191400079800025540009140002ab000094b
  | 3 => 0x2cb8000ca000036500008920003394000b8b00023580009e30002144000aaf0001cc80007e00002910000c1a00021480007100002e9c000a290002600000bd50002ac40009f60001dfc000b5c0002448000b19000191c000cf60001f3800079e000278c00078500024700006f90002420000b910002644000a840003520000a9a0001f9c00099200035bc00059a0001ff000071b000182c000a270001d50000799000216c000801000233800099f0002dec000c200002f040008db00028000006430001f00000add000247400050300026ec00098500022c4000a1c0002740000a5500023540009fc000318c0008f3000162c0007420002360000ac10001fcc00091e0002b8c000a98000326800094c
  | 4 => 0x156000059c00015b400043f0001a440005fd00011f400055500013fc00055300010b00003ef000100c0004ce0000fa40003e20001a3c000500000153400064a00014f40004b4000143800053a00013d40005780000f980006820000b880002f10001050000433000138400038b000108c00055a00012b000054100017040004ca0000e940004790001ab40002c40000df40002f60000e2800046000009dc00044200015d8000490000104800047f00016080005ad00018480003460000f640003220000c9000044c000144000026400010b00004500000ed000059a00012c80003d8000116000034c00018280004410000c7c0003a500014a40003df00012800004bb00012180004ea00012cc00046b
  | 5 => 0x23dc00071700026e0000aea0001e2c0008d70001e4c0007fd00023980007f3000181c00077700014e800081d00019fc00079900028a40007320001dac000b80000226400055a000244c0007f40001d100009c50002bcc0008bc00014480007b60001ba80007e50001d380005bb0001a3800083d0001e740008e000020a4000b150001eb8000a7200025c000087a00025ac0007b200015b800065500017cc0005990001f2000089900028500007510002524000a05000262800074e0001a7800075500019040009a90001ee40005f80001f140007c80001db40006f50001fc00007f300023ec0008460001e040007eb0001f5c00088b00020d000060200019340009410001dfc0007d600024ac0006c1
  | 6 => 0x2a34000601000263800085900022940008db00018c00006e700021e00008af0001c9c00087600014bc00084000015500006af0002928000747000209400095400023d800075e00020680006d900019d000082f0001bd800077f000104c0007be00018bc00086b0001aa000043900017640007c80001a300007b90001b2c0006f800022880007a10001ba80006d40001e980006be0001bd80004e20000fac00057b00020440009ac0001db400097c0001a04000723000282c0003a6000171c0006b20001b940008d6000205000079c0001e6800091300015bc00069800016580007890001ce000079d0001a0400065500025d80008d90001cdc0005380001d680007710001bfc000861000182c0005c0
  | 7 => 0x26d00007ea0002fdc000e8900026080009510002e5c0008330002878000a4d00018ac00097a000190c0008c400020780009ab00026e00008950001b1c000cb7000240800053a0002cbc00098e00025400008ec00039740007ff00022cc0009db00022bc0008ad00027a80004ab0001b000009df000215c00093d00023e400091c00027a4000a700002a6c0009630002d3c00099800025a80009fb0001df00006ba0002758000a1800026dc0009c30002844000ad800032440009ae00028280007dd0001bd4000ba70002df800082a00029dc0008ff00023340009120001e540008b200025b8000ae60001ef00009100002278000a02000234400084d00012b000094c00028280009f50002ef000092d
  | 8 => 0x2d38000a2e0003274000d530002d4000097c00030200008400002a1c000ab30001c5c00084b0001e740009da0001e200007d7000283c0008150001bd0000e180001fe40005ef0002778000b0700023a0000b3c0002e60000ab30001fd4000a4700029380009cd000298400053b0001c0c000a660002640000901000226c000aea0002ac8000ca40002c08000aae0002ea40008930002440000a6300024ac000737000255c00085000023200009b7000305c000c6600031d40009e30002a4c000a270001660000cc80002c3800098700029500009a500025ec000888000219800080b0002640000cb300025740009e400023f4000b3400023e0000a2800014c0000afd0002a5c0009f400030340008b6
  | 9 => 0x197c0005030001c0800084500017c000055600018780004780001aa000064e00010480004fb0000da40005720000edc00055600019fc0004f70001088000890000148c00038b0001cfc000676000183c00058f0001e340005cd0000dec00059b00014840006300001a8c00021100010b400065a00017140004be00013200005de0001810000729000166000057500016cc000529000167c0004440000af00003e7000190400066200012f40005c6000197c00068c0001d0000055100017440005980000b2c0007000001b400004c0000166800056900015d400059b00012a0000428000156000065d00011700005f7000152400070900014d40003e3000115000067500015980006740001784000472
  | 10 => 0x21380008430001bd800091e0001b180005600001c5c0008380001f6400084f00021580006470001540000764000108c0008b20001e8c0006cd000166800093c00018b800068f00018f800057200022780008470001c800006b500017080006d0000185800070000020780005dc0001be40006660001a100008b40001ff80008d5000223c00070c0001f880006b60001da00007ba000227c0006590001c040007bf0001ae4000aa80001a5c00089f00024480008e60001f380006c20001f7c00083200015d00005fd000144c0003ee0001aec0007320001db40005d00001cf80006c10001f3400084800017940005cc0001aa000084d00017c40006a000017380007620001b000007ec00020b8000702
  | 11 => 0x1b800006960001a240005cb0001d3c0006fb000194400081400018e80007800001f5000077f000159c0005f600012680007c4000234800060700016300008670001b140005ff0001b040006820001d3c0007490001aac0006b500015ac00061300010d40007960001d140003f900017e40007ed0001bbc0006370001b9c00055c000227c00063a0001b3800063d0001bc800052d00020280003b200014980005ce0001da000087400015a400080a000196400053a00021980003f00001a80000698000173400084700016880005df00018f0000845000167c0006350001cbc0004bd00017c80007250001a08000485000198400086c000164c00062b0001dac000605000183800074600015e40005b2
  | 12 => 0xffc00053100014580005ab0000f040002dc0000d000002c10000e700004320000d340002410000aec0002b600007b80004480000f0c0003120000d200004650000d0000034d0000f580002ca0000d380004e60000ebc00035900007540003be00012340003ec00012880002310000b600003fd00013180004cd0000e34000510000125400031b00012d00003520000b4400036300012280004460000a0400032000007f000059e0000ea000046d00010d40004910000c4c0004200000c900004f2000094800024c0000ddc0001fb0000b480002eb0000af00003bb0000ab00003b60000e2400049d0000bf40003070000dd40003280000f9800025b0000e800003020000d840003bb00010b4000445
  | 13 => 0xea000045b0000e280003b500010740004240000c080003ab0000a8800034c0000d780003ac0000a7c0002e20000bd800034700015fc00025f0000dcc0004f2000123c0002b500010500003700000e9c0003be0000cfc0003100000bb000039d000095c0003ff000104000018d00009d40004af00010480002a30000fbc000233000136400034b0000cd40002830000d3c0002a100011300001e00000a080003e50000e340003720000b5c0004ea0000cc000027200012f00002050000c200002a70000d380004fb0000eb800044a0000ecc00045f00008e80002c20000e7000026800006a000028e000128c0003120000eb80003f00000a6000039300010200003580000a78000454000092800033b
  | 14 => 0xf7800058000022740007aa0002264000a8d00016b8000799000239800083e000266400095a00021600008ef0001f240007170001d140008fc0001ae8000771000235000071b000158c000608000239c000837000220800075d0001f1000051f00019bc0007e800014bc0007e00002338000a640001a6400094900027d8000a15000145800076c0001d900009c7000235c00083a000193c00082200020f80009820001af80009ba00026b400064200014d00006fc00015840005bf000218800058d00020700007bc0001fc0000659000202000078000022480008d100025680007080001d20000328000198000095b0001d4c0005e700027140005f100020d8000c7b00015fc0007a60001dfc00089b
  | 15 => 0x18cc00071000029c80007220002eec0008d900021b000094a000213c00090900032dc0006370002aa80007570001ca80007900001da8000a1900022500007c70001d9800059700017700007620001bf80009200001d2400090e00019e80008690002030000a810001f280009b60002f1c000ad80001414000bcb0001fc000088c000194400063e0001e50000975000254800085800022640008810001f4000081800022d000095a000269400064000019a400069a00020cc00037200028900006a60002c3c0007e400022cc0009d20001f00000887000220000074000020fc00092c0001da00005b700021a8000b4e00029e800072000029b000081e00020f0000a3e00024140009e00001c280009a7
  | _ => 0

private def quotientT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x17c400089300027000009630003054000b560002664000a660002838000a930002bbc0009e100027d4000ad20002bcc000a0f0001efc000b8e00024680005ed0002ce000081e0001f640007c80002a200008e2000265400079f0002bfc0006c20001f6000088d00021e40007a90002198000c9a000203c000bcb00035dc000a3700017c40005fd00027d400085300025d00008a90002538000d2800026a8000bdf00023f80008df00023d000090a0001aec00083100027600006980002aa800060b000251400085c00030080008fc0002f280008510001ef8000a190001eec0008780001bd80007c60001e54000b330001d9c0005ec000290c0008e00001e940009e8000254c0007e70002b0c0009cf
  | 1 => 0x23a0000b2500029900009c10003520000acb0002274000bf900024d8000aec0002ec4000a860002c0c000d1e00029ac00079600020e8000b0f000263c00093d0002ba0000aff0001cc4000808000251c000b220001a58000a71000329400092c00026f4000b2300026dc0008b90002d04000e310001f3c0009be0003abc000bdc0001d500007c10002d700008cd00021580009030002214000c150002b9c000c6c000269c0006ca000263c0008b700020d40007b9000254c00085a0002f1000079c000228400098600030800006910002c600008ab0002838000b0d0002d0c000bb50001bf40009400002720000cef000215c0006f4000259c000ae80002738000a5f0002a54000b540002fdc000ac4
  | 2 => 0xf700005210001a2c0005a50001ca400071d000143c00068f00019200005c300022a80005700001bc00005a600019900006eb000154c0006cb00018f00005920001b34000593000162c00047400015d8000768000130800056f00018d00003d000018e400068c000181c0005ae0001d440007e300010c00006e900020ec0006740000b0800040f0001a1c0006200001a6800050a00015b40007bd000144800071700019100005ce00018700003fb00013e0000501000141000033e0001d040003b500016e400051e0001b6c0004d20001a000004f10001d8800069000017b400059400011c400050d0001e440008a00001a3c00034b0001c9c0006360001544000774000177c0005990001a880006a8
  | 3 => 0x1d2800066000027a0000a9d0002550000aed0002134000753000349000085d0001f64000ac300022cc000aae0001cd800097100028e40007d20001bec000879000251800083b0001dd40006ec000291c000ad300027040007db00021c00008990001d900008390001c9c0009370002c740008950001b040008070002a30000cd10001e70000ae70002144000c210002bf400089c0001b840007940001fbc0008b20001d8c0009d200031780006dc0001c5000088600021b40007ed00025800008030002700000b4c00026f40007cd0002a0400081b000256400091c000289400095d00023400006a700018ac000b7c00025980008040002b100007cd0001b58000bf6000195c000aeb00027bc000925
  | 4 => 0x219400082700034240009690002cb4000af300023840008250002adc000965000257c000a970002f080007ee0002090000b6c00027040007290002d080007a50002dc000087200025b00009a70002478000b7900025fc00063c0001e48000a980002bf00009d30002fb4000ad900030f800073d0001764000a080002b0c000a2d000262c0009fe0002230000cd60002544000b6b0001b9800094d00021880008190002150000aa400032240007bf00029f000085900030d400046e00030880009e7000309c000b010002ba00009590002e58000abf0002ae0000ae1000225c000d38000273c0008d10002038000e1b000334c0009820002e54000b190001dcc00094f00024a4000cc00002a54000c32
  | 5 => 0x22140007bb000353c000db80003024000a6900035280009bf00037f0000b8900021fc000b09000295c000d880002a98000b2f0001fbc000b5b00020980007980002c0000077400028840008e30002df0000a1e00035fc0006280002f0c000a9e000226000085100027040007340002580000b7300024fc000a270002f0c000b660002404000a100002368000d680002fc8000bad0002cdc000d170002968000a3b00029f0000a770002c38000abb00025f800094b0003688000a36000354c00098c0002b54000cf300035c8000b7f000383800097200024e8000b0600022fc000ae80002628000b420001750000e4e000275c000a7f0002b500009f40001bf4000b0e0002bc0000a570003348000b62
  | 6 => 0x26d8000a760003584000d670002cb40009f200032e80009c10003434000b5e000274c000abb00024c0000c1000024740008de0001dbc0008df0001fe0000c0f00020640008fc00024f0000a680002ba8000c2300028040009e30003278000b6d0002c54000b900002ec40008430002a74000bc0000239400090400029e8000d0000028e0000b070002b98000eda0002b14000aa70002fb4000d7000033a0000c7b00029480008540002708000a940002b44000b7b00032b8000a30000383c000bb50001d78000be100035e80008c50002c840007030002994000a78000320c0009a600026c4000b3a0001cf0000db90002b94000b6b00028a4000c090002424000c0e0002d84000b260003298000b6e
  | 7 => 0x16640003da000279400078c0001a08000612000204800065000025ac000620000173c00067c0001bf400067f00012bc00072400016cc000496000152400065000018f40005890001c440005e90001d2c0007fc0001a880004360001c9c0006ee0001d4c0006aa000208c00061d000210c00054000014ac0004d10001c48000802000173000072c0001ad80009b80001a100006b00001b7000087300016a400058b00018b800076b0001fd00005160001ba40007220001f7800051600027d800068f0001b9000082a0001f00000545000215400044f0001e5c0007890001e7c00066200018d800065c0001500000a290001dc80006dd0001ce00006b7000153c000690000173000081800022980008af
  | 8 => 0x17340008e4000203000080100023d400085500024580007f60002b5000086300027f800082300019ac00099b0001688000913000231400074a00013980008b5000197c0007be0001c780005d90002b440008000001f200009230001e3c00083e0001ab40006780001bb4000a1600028180006a20001a600007cc00025380009d200022ac0008ef0001f34000b1200029180006e400024bc0006a700021280008670001e1c00094300025cc00094c00018e800075c0001a9c00079e00024a000081c0001d5c0008740001e1400058c0001d74000809000233000085000024e80008e800023f400075d00019a00007d30001ec800068300026000006370001d0c00083500018f000099900026ec0008d2
  | 9 => 0xf480009780002b100007630002ee8000a9200023f00009080001ee800088d0002edc00079a00028e000067e0001e840009d0000218000075700023640008b7000214800075e0002588000974000279000086a0002d580008e1000175c0008b900022980007900002f90000afb00030f00008a60001a8800094800022200006de0002178000a9b0002310000cc60002a680008d7000212000052500029c800083b00020f000085400022f800088b00021580006450002c200005d10002ccc0008400002f7c000b3d00022ec00070e0002180000ba100022900009cb0001e9c00099000026bc00098400023f8000b94000264400094c00030880009bc00025d80006cd00020380009fa00029b4000890
  | 10 => 0xf1400049a000163c0005ba000179400048100016b00003cf0001bd000040e00016c000053a0000fb80005520000bd8000668000158c0002ee0000bf00004680000e280004190000e640002ae00017000005ca0000cec0004360000e9400059900012e00003d10000b4400062c0001844000357000138c0003f400018140006630001708000502000116c0005ee000153800035c00016e40004cf00011280003ee0000f8c0005c10001aec0004dd0000bd000032d0000d5800048800013480004420001284000483000162c0003920000da400040d000122400055000014d800057600012780003680000c480005380001260000285000186c0002d80000f340005650000d8000061d00016740005c6
  | 11 => 0x9c800045d00015d80004f700017bc00051300012d00004ce0000dec00030d0001330000341000173c000246000124c00054b000104400017d00013f00004b000018ac0001d6000130c0005870000f3000048b000156c0003230000b780005510000fb800046f000160800061d0001b6c00040e0000e500003ee000173800030a00012200004d30000df000054a00014240004e7000100c00034600013f80004ed00011ec00026300015880003dd000137800026600017f80002db000184c0002fa0001a6c00062800015e800043200012800005b600010300004ba00010b4000689000124c000330000133c00078b00012a00003e200015bc0005f4000115000042500010300005b000014c400055c
  | 12 => 0x15b0000878000262c0007220001554000adc00014680006f1000117c000b760001e540008bf0002904000708000231c0009060002144000631000175c000a3a000217c00073d00024f80008aa0001c3000082a0002aec0007be00012540004b80000f2000054700015700005be000246c00087f0001fa4000a4f00026f00008c80001284000a3b00023b400074300020500009a90001c840008610001fc000099e0001ad8000d36000298c0008360001a5c0007e30001c080008220001ec400061d000246c00086d00016c000060e0001bf80007b900024800008860001fac00061800024100006070001f8000080e000163400071b00024740007bc0002974000add0001c0000062700020ac000a99
  | 13 => 0x214c0007ad000272000072e0001b7c0006f800019a80006ca00019280009a100021e000065300024940006ed000176c0006d60001be40005df000175c00079c0001cac00062c0001bf40006c200012c80004d20001a5c0009b20000d3800076300015280006fd00011a40006a6000223c0008b60001120000938000135c0005000001ab00005ce00019100005800001b1c00073900021ac0005f300014c400083900018140009f30001a9400089600014240007270001c300005d10001b3800071d000227000075200012c000079300015c80007e900017ac00064000017780007010001f9c00074000016340006b40001ca00006b60001e840007150001e8c0008650001b7800054200013d00006f2
  | 14 => 0x18d800097f00027b00009410001f28000cb70001b280008400000ef4000c6a0001eac0008b600026a400079b0002c60000a5b0001eec00074500019f40008c100025040007800002cb00009a10001ebc0007040002e680006420001b100006b0000122c0004ff00020400003fc00023500009c700025d8000b1a0002e4800076f000172c00088b00027f000061d000242c0008d10002850000cc200023a0000a630001c7c000d4c0002aa00009f7000176000084000024640008a400025f80005aa00027340008c1000244c0008ad00026f400075c000217c00084100013f80006bc0001e3000085d000218c00087500017ec0006400002450000a2f000234c0007b900020780006b60002b08000ac8
  | 15 => 0x2290000bc30002b1800077200022ec000a8500018b40008ae0000d34000bb50002078000855000313000095e00029a40008040001aac0006b100019b0000a6400022c80008780002770000a0a00017c00009680001ec800099d0001bd000076500019b80006710001ef400043700029ec000a2000022940008f20002f8c0009250001b48000a3d00028f80005e9000215400088100025e8000b3a00028fc000a910001d44000aa3000255000085400019ec0007fb000213c00091900029600006cc00022e000092b000204c0006ee0001ec800085000023e40007c80001c580007c50001bb40009b90002638000844000195c0007fc0001e78000a40000245c00082c00021f00007bd0002b6c0009f6
  | _ => 0

private def quotientT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x128800061b0001b400005f00000f700007920000f4800050e0000ac400069800019a00005bf0001abc00059e0001ba40007870001158000415000129400070000018500005bb00021640004fc00010cc00047000019e00005450000cb00003f300010a40003d700012800002e900019b000075500016180006860001b700004da0000eec0006040001510000544000170400052e00018340006eb00010cc00064500015d00008830001960000606000105000050e00010780005640001a68000467000150400056c000130400052800014480004cc0001a000005ce0000df40003c4000168c0005c90001b4400063900014e00003ba00018f80006b3000175c00074400015540002b300018ac000685
  | 1 => 0x28080008f300024b0000a0800022d0000a2700024580008580002590000af800014d80009cb0002b4c0009490001ce4000b260002e080006cc00015280009a70001f900007480002c6400087d00021c4000b4a0002fc40009ef0001a740009fe00012540006250001ebc0008640002a440008c60001e0400091900023a4000bbc0001c1c000ca100026200009270002d9c000973000200400063c0001f8c0008c000023c0000a9300030a00008880001ac40009f7000237c000ab7000234c0009430002c10000cb00001ce0000a22000297400079100026a800080200022fc0006ae000267c00096d0001f9000088e000235c0008d200028e80009e60002178000ae900025840009d00002aa8000957
  | 2 => 0x294800090e000293c000a3b0001e0000086e0001ed40006e60002378000a730001998000852000296800075800019580009f6000255c00046e00020b40007aa00025380006a700027980008b20001b0c00060a00021a000099300012bc000a860001a9000073700018bc000962000256c0008c000012680008d20001bec00065a000207c0008db0001d400008b8000219800089b0001e9800059b00017bc00090c0001d440009400002198000941000195c000a1d000230c0007e300025200009c800024d80009e90001a640008b0000248800097d0001acc0008b000018fc00085600022c000093b00013c80008da00023340008300002290000a070001f440009290001f3800062e0001ca40007f4
  | 3 => 0x29380009e90002924000bdb0002b38000ba800028b8000a3c0002170000c4200012bc00087c0002f68000a2000025bc000b6100027240008960001b280007a5000260800082800031d800098c00022600009b900038700007e60002078000c71000147800059a00026d800073a00029cc000a5e000279c000b0600025d00009500001c1c000bca00028b00009dc000323400096100028c0000aff00025fc000a170002720000aaa00033ec000a330001c2c000a670002e68000d2f0002d1c000a410003410000d030002528000cc8000356800088600021380008f00001ad400086900023c0000c630002044000a860002378000a3500029b4000d8d00022280008490002f80000a560003248000a39
  | 4 => 0x2c48000c220002d640009e1000243c000a6100029bc0007850001df8000b25000168c0008020002bac000a0e0002040000922000226000065600015cc000af30001e940008c20002954000b370001c98000ad400025b8000c970001f88000ba9000207c0007a000026b40006570002f84000a0800021840009af000269c000b2200021c8000df10002f98000a3f0002b6c0007790002608000b880002e38000aa5000264c0008830002ab00008810001c98000c430002960000b9a000320c0009250002844000bce000277c00096400024c80006fd0001fc40005930002258000656000219c000ad00002150000978000234c000a3f0001f50000d1800023600008a60002c040008f700032ec0009ab
  | 5 => 0x1e4000057f0001f3c00062800016500006780001a4400061a00016b40006e6000089c0005c30002194000670000134c00071f00016a800042a0000f1800054a00017b400067400021ec00060600015e40005d20001c74000727000140000080700010fc0003ed0001bb40005900001d7400068f0001794000576000133c000687000152000086200019380006cd0001b640004dd0001b7000056d00013d00006030001bd00006bd000217400067c00011f400081500018800007fa00022bc00074100020cc0008b700010740007470001f440004ba000143c0005b3000144000036c0001b0c000792000182400060000019680006a400019600008bd00017340005b50001cd000057f0001f4c00069d
  | 6 => 0x1dac0009f20001b4400073c0001e4400076e00028c000080e0001d7c00092d0001f400008160001a70000a7600016780009b900021a40007b20000ecc00083d0001c980006aa0001fa400055100025380007e10001d2c00094d00021600007d40000dfc00046500020840009d10001da000065700015d800082b00023880007ad00021440007df0001a0c00080b00029d000094700023700005670001f200009c900023840008520001dec000b1c000166c00096d000193000071e000212000074e0001864000871000149000086800020e000074b0002b840005eb000204c00069800023b8000680000202c0004bb00020140006370001efc0007700001afc0009100001fdc0008ed000259000088b
  | 7 => 0x190c0008070001d2c0007fe000188000072a0001bac00061300018280008720001a3400066d0001e4c00061800015bc00083200019c40003fb00019ac00063d0001db800051d0001fb00007110001aa40004590001d6000081e00013d40007ca0000fc400041600017a400094e0001b0400078700010640006f70001ae40004480001a8400071d000168c00088a0001df40007110001b140003490001a680007dd0001d380006a300016c000088e00014600008940001a70000678000223800074a0001a3000084900012540005e20001bc000086b00017c800075a000146800061b0001d14000730000146400066500018c800067e0001c1000087c0001a8800075f000176c00047600019d40005e6
  | 8 => 0xfc400057d00012840004f300013e400046e00017bc00037800011100004ca0000ecc00055400012100005f70000d0c0006d100012e800041500009b40003890000f280003130000dfc00027e00011140005bb0000d040004db0000e240004ba00007dc00027b000119000053700011300003b500012140003c8000118400044e00014a80004460000bd000033300016c8000458000132c0002ca0000da400040c000114800049100014f400051700009c00003dd0000d740004120000bcc00038d00010c40004ed00010d40005fc0000e7400041400014b80002d7000116c00023400010700002b300010e00002e200012f400033800015d00003c50000cbc0005a900012b800048600014a80004d6
  | 9 => 0x11380004b600011680005f20000d8000047d00010480003730000e5400050f0000b0000032f00015380002f400010240004ee0000d5000014c000111c000370000184800023d000136c0004e90000c640002d100012a000048300008380004a6000077c0002ee0000c880005d600013680004d90000d100003950000ed400020d0000f8c0004580000cd800050700011380003fc0000f540001fe0000cd00004a80000fa000030500010240004570000d280004ca0000f6400043800014c400038b000120c0005a70000ef00003720000fe400058d0000870000466000090c00042d00011e00003be00009800004df0000d680003ee000115c00062f0000fa000048d0000e080001e40000ed400036f
  | 10 => 0x173c0008cb0002524000785000203000079b0001648000611000167800078300021440006c800023ac0009af00021fc000a380001ff0000938000200c000c570001bfc00093a0001b6c000a92000292400054c00025600008940001da800050600019fc0005c0000168c0007e20001c740007630002534000c9400027e4000a4300018f400092f0002248000a1a000217c000adf0001e8c00080b0001d2c000656000115c000bc700024d00007b70001f38000a320001dd400067500025a80005430001b9c0009bb000196c00067500020d00006700001e7c000a340002960000865000256c00071d0001ac40008e500018400005ae00022700008db0002e34000cb00001f30000a030001ee40008d6
  | 11 => 0x19f80007b0000221400061800022e000063c0001b4c000601000144400071400027540006a30001e1c000848000195c00063e0001ea000084700018f8000987000125c0007c700012a80006de000219c0004a600014fc0008ed00019e40007d7000160c000838000148400062d00020ec000886000157000097b00018940008b8000191c0006a400016fc0008110001e340008f400022f00007370001d8c0006150001a740008cf0001d5800086d0001ab400084800019fc00048b00022080006b400020a00007f600018a00008c500022280006fb000138000064200020700005820001ba80006cd000184000088d00021cc00072e0001bd00008300001d500009b70002b500008a800010140007db
  | 12 => 0x1e88000b7e00026d400089f0002a4400089700026000008250001f9800094e00027b80008400002c880008fe0002a04000dc500027c0000af000027dc000c0200022f0000a0100025a8000b8700030e800069200028f8000983000297800061e0001fc400064400021000009010001f5800084300023fc000ed000036340008f200019980008410002fe800093c00029f80009b900029f8000c150001f0400095a0001b280009e100022200008e100020d8000aa70002ea40007420002e380005060002218000a3e0002b0800083000029b00007fa00018ec000cca000265c00088c000238c000a6f00021e8000943000192800057f0002508000b2500026680009f90002848000b3d00027d4000a66
  | 13 => 0x2128000cf100027300007c20002c840008840001fe00007880001c00000961000247800071b0002ee4000aad0002784000ac5000263000094a00023a4000cb40002200000bad0001db0000c0b00030c800089500018d8000c46000277c0005f200026040007f800023b400092b00027900008e300023dc000dba00037940008c60001de80008920002d080008ca00025f80008ec00022dc000a580001d88000991000135000086600021640008920002a40000b530002e9c0005c10002f6000067a0001cc0000b4100025c800070b00025a000082a0001d5c000cb10002a640009b4000257c000ba700026040008e3000165c0006fc0002274000cae0002be8000b410002ac0000cd70002628000a3c
  | 14 => 0xf900006540001568000486000170c000560000121c00039600010b00004d30001aa400046b000164400053b000185c0006ad00015c800055400013d00007a600010300006a900012000005da0001be00004580000fb80006da0001480000310000121c00051300014340004b700015ec00052e00012340007c90001acc0005580000b4c00050e00018ec00058f00015e000051c00015200006420000fbc00053c000109800053000010a80004bf000164800065b00013ac00033b000190800037900010300004f900012c40004bc00018c000048d000100800067400014340003a00001614000663000153000068d0000fb800037900013a80006c100014e40006be0001af40005f10001104000615
  | 15 => 0x23d80008de0001f5c000abc000255400075f00023a000074a00023ec0007df0002384000966000202c0009ed0002120000a4a000279000081b0002188000c8e000215800099b00022780009a800028840007e70002e64000ae50002380000a040001dec00085400021080009e2000234c0006ac0002510000a36000230c000b3e00022cc000bf800027c4000b540002f980009b90001d440008f500020c00006d6000192800093f0002cbc00071900023c000096d000206800079d000236c00076b00024f0000c17000215c000a0e00026e80008370001ef80008d300027380007e200027400009f70001ee80009af00025dc0007eb00021740009eb000230c000a8b0001f8c000c4e00026f40008b1
  | _ => 0

private def quotientT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1e2000086b00024c4000892000216c0007690001ecc0005740001c940006f000020480009fb0001ea000083f0001bcc000889000249000068900021000009930001cc40009190001be00007f900025f40006410001bf00008250001d84000a850001c680008b80001fe000079000021b000070100015d800076f0001f840009ba00021ec0009380001908000a1e0002190000a3d0001dfc00085d0001ffc0006560001ccc0008b60002508000934000254000097400020f0000558000260000094500024f800099e000203400093c0002e1c00084f00017f800080600021580006e400020b00009240001920000a0b00028f00009370001d74000a1d0001aec0008d70002d34000a05000181800094c
  | 1 => 0x29a800099f00028f0000d510002c7800074800036780008d40002a2c000aee00025a0000b0a00028a4000b090002964000ce4000243c000b220002330000d0f00024280008840002e14000af700031bc0006f20003d60000910000315c000c1f000232c00090500029c40008e100022a00008a60002840000b4f00028a40008870002738000c080002af4000d420003830000c200002dec000cfd0002484000841000272c0009e00002ac4000a1c00026c8000972000318c000a4a000332c0008600002ab4000e660003474000cef00031cc0009e30001da8000bae0002570000872000266c000d460001e04000bac00026a0000a530002014000b1f00020040009a70002b28000d5f0002ff8000b73
  | 2 => 0x28ac0009e7000271c000c060002c8000078b00033a80007fd0002340000a76000240c0009080002308000b95000265800096300024700008c60001aa0000e990001f4c0009230002460000b9700030040008190002d60000b88000303c000b2c0002888000b380002abc000817000286000092d0002558000ad100029580008be0002e44000c7a0002948000d35000333c000a1100028c4000bc100026c800087d000209800085b000281c00098b0002b78000ab50002dfc0007d500034e80008dd00020b8000eb60003130000b5d0002b040009340002294000aac00028840008310002714000d08000208c000b740002550000a340001ae4000c040002414000b0400028b0000db20002c80000b63
  | 3 => 0x189400052b000195800071d00017880004490001ca80004000001a880005eb000149c0006e000016680006e600014f40006d500014c400058f0000f640008860000f140006390001a2800067300022640004720001bb40005f40001ab8000718000178c0006f90001ed80004d300019f000054c0001518000515000151000060500016600007a6000173c0007e60001a6800082200018d40006a5000132c00049a000166c0006b300017940006290001ae00006a70001930000565000204000067f00015d4000862000199c000750000214c00047b000125400065e00014f00003bf000188000085900010880007a100014a400074f0000ff800075b00011180006770001d2c00087e00018cc0006f5
  | 4 => 0x22c8000a6400018d8000a5d000223c00058d00024400007b2000257400084f000292c0009280001b70000a87000195c000aa500023b00008820001c74000a1d0001fc80009ec0001e7c0007420002bac0008220001fe800087d00020f00008fc0001fa80007e600024340008fb00027e80006510001fa000092d00021040009de00026c4000913000222c00082700027e00009f4000237800084200021d00009db0001bec000b2f00021cc000a4e000283c0009250001c600007bd000270400082400021e40008280001cd80007410001d3c00079200025d00006ae00022640007d100026900007d00001be80007dd00024c80008890001e0c00089a0001e880009250001c34000b0f00026d4000810
  | 5 => 0x111000092b0001fa00007b800020f400078d0001ed000066900016d8000630000258c0009280001c9400079b0001af00007dd00021e000062c0001c900009480001b0000082c0001ba800074d00027c00005a70001eac0007ee0001ce000095c000178000079800022b400075f00023840008a400017200005f40001d700007c0000201c0008ca000173c0008fb000232c0008e300020040005f400026380007d50001ea00007990001cd0000a1700023440007d4000208400060500025c000080100025f00009ee0001b5c0007a500026a400092800018700006f200022000004f80001e780008310001f28000906000220400099b0001e640009ad0001cec0007ac00027bc00083700019c40007b7
  | 6 => 0x125800061d00013a40006b400014a800031a000144400027300016000004b6000141400050500010ec00055a0000de800065e000124c0003e5000100c000592000106c00056a00012e4000410000137000055000011b40004b800010840005f100017640004ad000143800045000013c000042200018d000054f0000ff4000661000165c0003da000141800042700011c80004ec000113800058f0000db400047d00009780006aa00014900005b100013b40004290000b60000497000112000052e000123000045600014ec0003fc0000b4c00028e000111c00044200011400004fb00014a80004cf0000e7c000454000129c00036f00012d00003f800011680004150000f880005cb0001714000538
  | 7 => 0x93000057200014180004bb000115c000470000135000031c00008dc000291000119800054f0001238000454000140c00046900015540002290000f6800063a000134c0004050000f44000479000158c0002e30000efc00035400012f80006120000cbc0004a100011dc00032a00013b000055c0000f50000280000138c0004b900014c40004a20000a740004190001108000541000121400036500014dc000550000110800032d00012940005d700015440003f3000136c00038000015b8000419000159400067c000108800056700018b80005170000c2000039200015b400033c0000e5800039f000123400064200011cc0005050000e400006850000dd00004eb00017780004e30000b74000559
  | 8 => 0x13a80007ed0002b280005e900019f4000997000211c000af30001e2800095900024500006cd000239c0009a2000243400080d0001eac0009240002510000bc800023580009c9000277c0009cb0002bb000073d0002374000b130002590000717000186800060e00016d40007f60001afc000a1c0003074000bd900027d8000b1a0001b2c0008cd00029c8000c2b0001d8c000c5700018f400087c000223800074e00019a4000d0d0002ac40007d20002c08000c6000029d000060e00021b800072700021cc000b4c000135c0006d40001e100007fa00021740009c90002e400007f5000303800071c00024180007ba00024580005a00002fb800095d0003028000e9900023ec0006ef00020cc000a05
  | 9 => 0x216400076f0002808000482000272800079900020d0000ba0000223c00098c0002f2800057100024000007e90001b1c0004520001e1400091700022380008d00001e6400095b0001bec0005ac00029ac0004930001b7c0009bb00021480009ce000198400080900014600007510001e3c000b6500021d4000b150001b20000949000194800056d00020300008800001c80000919000244400076b0001f2000079f0001e8c000b46000257000076d0001f280009f900027d00004bb0001c100007c000022b400095f0001c2000094a0001bc00009dd00014cc000752000288800071f000200400060d0001de80008240002cc80006ef00026a80008210002180000ba7000291800060b00017e0000874
  | 10 => 0x1aa4000aad0002d280008380002628000b4b00030b0000c5800023ec000b2900028a40008a00002ac40009620002ce4000b6a000270c000ac00002b7c000bc50002b30000b690003178000b3b00031a40008360002828000c37000324c0008bd0001fa00006c800023640008a700020a0000b500003034000daf000346400090d0001f0c00081c000392c000b2a000281c000b1b000250c000cf5000257c000a170002154000be800028740009990002be8000ced000385000078c0002bf800068d0002a70000c2400025000008be0002ab400094d0001eac000bf200028100008bc0002e14000abf0002cc400081a000260400054000032dc000cfa00027dc000bb90002d440009760002ae4000bbc
  | 11 => 0x2248000c8500031440006a30002c54000afa0002cf0000c700002160000bd9000299c00081700032c8000c2f0002b4400093d00028d0000a270002a8c000ceb0002de4000dc10002a6c000d070002fec000ae700016f80010170003120000919000284400087500024980008e20002964000c840003210000bec000392c0009f30002400000a290003920000ad80002678000a650001da4000afa00026dc0009c60001fe0000a00000260000099d0003438000dac00035fc00076a00030a40007de0002868000dcf00022400007d40002974000aa1000251c000bc70002d24000a810002e9c000dc60003388000912000273c0006790002ebc000e7d0002d1c000d2e0003140000b250002ce4000ae4
  | 12 => 0x108000059f00018b400032f000170800064b000184000073700015600006560001d5400043500019840004d90001b1c0005a200014bc00058d00019c800074600019840008080001b540005850001e300004d600013500007850001a680004b800012c800042500015100004b100014c00007390001bf40007270001b880005b00000d6c0004e30001f5800061700014800005ae00012640005f3000119c0005a500016800006bc00016600004320001be00007300001b740003bb0001524000446000134c00065100014c00004a2000151000061900013500006b2000186000047c000192800063c0001ccc0006670001acc0002c40001c4c0006ef00015f000086800019d00003e40001574000665
  | 13 => 0x24040007bb00029bc000ab1000214c000a070002c04000b540002ba400096b00024f80008df0002304000aa200025b40008580002a600007a60002208000bd000028f80009ae0002aac00095d0002864000b410003104000ce10002ce0000bbf0001c440008b20001f940009e300021dc0008a40002d040009900002400000d4100024a0000cbf0002f8c000e210003080000a780001e2400092a00023640007fa0002420000a1300035b40007fa0002f28000c150002edc00081300024700009180002a2c000f1f0001d40000ac40002938000a27000227400090b0002f0400090d00032c4000a9d00027240009d7000341c0007810002d28000a520002518000d3900025400009a70002a40000a30
  | 14 => 0x28ec00072c0002fec0008510002654000a2b0001fc40009cc00029f80009c2000292c0008f500027d80008e80002484000719000254800076700026b00008400002d30000a68000222c0006b60002834000778000241400084900027b4000bdf0001bc80007a00001d580007d80001cb00009dd00024780008e7000213c000a3d0001ff00008b100021b4000b2c0002410000a640002478000817000208800083e0002230000b1100030080008a700028e0000b0600032cc0005df00021c000094a00025f0000d2d0002124000a6d0002800000c2f0001ca000099c0002834000a4100028b40009010001f18000aa900035a00008b2000261c0009810001ca4000b51000299c0007770001fd4000950
  | 15 => 0x27ec00088e000354c000e5d0002a20000a460003ea4000c320002e70000c2700023d0000ac80002a50000be40002e14000a610002758000a3c0002260000c840002d9c0009a800035a0000b540002e90000a83000428c000b860003acc000df2000248c0009430002a200008990002268000a980003088000a7000027180009c40002bc4000cf5000357c000ffb0003afc000cba0002e20000db5000297000096b0002fac000b2b00031bc000b81000326c000c330003f00000b57000369c0009c900032300011730002e90000d7b0003760000bd000023c0000bff0002b08000a5a0003400000e1300028cc000b79000371800099f0002dc4000d1d00021c0000c86000325c000bb60003434000d67
  | _ => 0

private def quotientT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x29f00009c200034b4000bbf0002c340009d70004090000b280002aac000cd400028ac0009960002860000bff000294800089a000292c0008770001fa4000eed000277c000ae00002e68000de30002f54000c150002fd0000fa40003710000d4d0002cbc000b880002c5000085e0002820000b5900033080009aa00025c8000a600003298000f0000037f800106d0003864000a71000293c000c91000306800090e0002d0800096f0002b6c000b0a00035ec000e960003750000a040003908000ace000285c0011230002fe8000c5b0002e84000afa000266c000a090002e300008b50003274000f6d0002a90000bbe0003804000a4c000286c000df60002480000d8a0003084000bac0003208000c24
  | 1 => 0x19580003ac00022d8000654000185000055c00020d00006b00001c38000737000153000058c0001b1000063b000196c0004c600016700004dc000107c0007a9000188c00075c0001d1c0007250001fdc0006910002304000704000229c00081900016f400056d0001d480004de00016dc0006450001d6000045100012f8000704000166400081f000207c0008c50001c4c0006fb0001b1000063700012f80004fb0001ef00007510001d3400062f0001fd000080600022a4000653000208c0006980001990000aa20001ac40006de0001f2800067f000134400071e0001da00005a50001dec00082f00017f40007fd00023880005ae00017f0000746000140000089f0001c180005ea0001d580007d1
  | 2 => 0x253c000a400002138000a7b000250c0007ae00027f4000b890002b4c00098a000318000083300020b8000c370001c90000a0d00028f00008a200016d80009c60001fd00008aa0001ee00007060002f3c000add000248c000a4600027a00008cb0001dd000087c0002270000a0e000273000077500022100009960002a38000b8b00029340009960002758000ac300029000009ef0002e8c00090c000269c000aaa00028d0000b8400028d4000b360002d28000b11000241800082c0002dd800098900020ac0009c400019980007e200022a80008eb000298c0008810002ce80009820002f3400082f0002064000827000298400081500023100009500002050000b4b0002518000a240002b20000969
  | 3 => 0x1a4800088a00025980006c2000270000093a0001f18000b1c000224c00089f0002f3c00083800027200007df00020e400083d00024e80007350001ac000081200023480007ff0001df40006b40002c7000070b00027a800081200025e800092800015e800074100020900007b100020f4000adc000241000078000022fc00085f00020a00007ff00020b0000a0f00024200007fa0002af000062400025f80008cc00023ec00095d000261c00089300025600008af0002ae00006e900026a00008c60002118000c480001ba400082000020d8000b860001db40009900002d0000077600023e80007d900020d80008e9000259400092d00021b40009890001ed8000955000271800068800020540007e5
  | 4 => 0x127000054c000180c00063f00015e00003fc000146c00043600015cc0004f200017a00003dc00013200005bd0000f2400056b00015280003220000bbc00045a0000e5000042a00010200003d0000136400078b000135000052e000123800052e000159c00047e00010d40004fb000115800042100018400004c100015540006e5000166000041d000161c00053b000107000044100017280005930000e800003fb000133400062600018a80005bc00014600004bf0000dbc00048600013a800053e00010ec0004b200013f80004390000dc80003690000fc0000542000168c0005da000168000044500010640004c100017100001fd00015c80003e700010c00005b400014cc0004b600018780005f7
  | 5 => 0x10300004c6000152000044000015700005060000f880005a6000106000046a00016500003d000016a800035200016340003b4000160000022400011500004f40001a100003e000011c800040600017c800038a00015f000030a00017200005fa0000bd00003b600010780003f20001080000688000158800039200016c000046600010c80003d40000fa000042a00011500004ba000153800031c000142000058800014780003c60001758000496000154000045400018280003d400013e00003a0000136000074c000151800052e00013700006f80000bd00004de00019980005060000ef000031e00014780006da00016c00004120000f780006400000d800005c800014a000035200012600004d4
  | 6 => 0xff00005e30001ff400071b00011c8000652000181800046c000191800088200015f40005ac0001f0800073a00017580006c7000162c0007c70001f740008da00017ac00070600018540007150001bc8000734000189c00065400021d80004b800015a8000744000149c0006f70001d54000710000212000080800022740006390001e280007f5000180800079100016600008cd000141c00082c00012d80005fb00015b8000b57000213400063000016400007680001da000056000018a40005d60001e3800070d00015b80004460001f280005d9000124c0007e20001bc00006810001c1c0006620001a0400075100018600005a7000209400076000023f80009440001a7800067c00019b80008bd
  | 7 => 0x132800063600018840005d600016800006690001e1c00068100016a80006f90001a600004850001b2000072800014dc00045a0001bb800069600020d40006dc000107800062f0001438000634000166400063a00013c80005950001ee000061600017a00007a900013ec00075b0001a7000086600011000007500001c900004b2000158800053300017f00007180001ac800086d000162c000744000108400062400016700009b90001d84000743000121000056d0001aa00002f400017f40004c20001ac80006bf00018a800061e0001f6000079d0000cc000066900018bc0005fb00013b80006780001cb400063d000185400065500017f80005540001e5c0007870001f5c0005ae000136c0006c1
  | 8 => 0x15d400072f000235400083300019d000071c0001ff00005f00001a100009df000189c00068600022700007da0001c5000082e000182800099700022d00008900001d6c0007a90001eb400078b0001da40006dc0001c1c00068100027a8000616000182800072c0001a580006ad0001dec000867000237000092e00029500005e30001fc80007bc0001dec0006ed000197400086d0001af0000a6b00015ec0006ce0001c50000a8900020e000071b00015ec00077c000255400069900020340005a900024040007920001ec80005cb000264800065100012d0000892000176c0007540001ac800083d0001c8000082100019f8000526000211800095500020f800078d000207800076c00021e00009ab
  | 9 => 0x218800095000027f80008d200023900007d900020a400079a0001868000c020001a340006cc000291c000a6e00019a00006c70001f94000b33000266c000a580002250000aad0001c8c0008f50001a0c00089a000151c0009ce0002f9400083b0001c2c00092f0001eb80008160002774000aba00025b00008ed0002f8c0007fb00024fc000a57000246400068a00018340008a7000191c0009ab0001a1c00074e00022fc0009d50002604000750000197c00080a000263400089400026180006be0002a6000099000020b00005190002bf800077a0001c980008e50001fb0000a5b0001cb0000a9000021e0000a610001ba00006280001fe8000be20002b6800080200025c4000ad90002800000aa5
  | 10 => 0xcf000049000013dc0004f50000e6c00056b00014240004130000eb400059c000132800041b0001404000592000139c0004c6000131c0005820001a0c000630000101400061a00015e80004a4000109c00051600010600003e800019a000038700012900004d900011d40004b9000136400065800013100005550001b140003d00000fa40004f100012bc00052000013040005ee0000e380006740000a940004ba00013580006fa00017000004b10000e8000043700011e800036c000146400033c00013300004b600014180003ce00019800004aa0000ec00005fa0000f5000048e00010e000058c00019080005db000125c00038d000143400057500017400005c20001698000404000144c0005af
  | 11 => 0x1e040006950001f580008ee0001b400006e300023240006470002234000912000150800081000021ec00087a000199400080800020f00007c00001fcc00089c0001d8c00072c0001c9c0007570001f2800097100022000007cb00027200007eb00018b80008530001c3800083900023fc00069f00020a000068500022d00007f000024f0000ab90001c140009bd00021ec000831000185000082c00013cc00063b0001cd40009c800028f00006910001abc00076f00021880006980001be0000811000233c000a8b000190800076b00028380007ce000164400073e000209c0006ff000207c0008510001b8c00086d000232400072b00020940007c700020640008380001c8000099100022a8000840
  | 12 => 0x1ad400071d0001f1c0007ce000181c00089e00020a40006730001c780007f100016480007db000213c0008090001ca00006e2000242000055f00028c40007060001eb00007590001ad00007d90001b0c0007d00001b0400049f00024ac0008710001c480007a30001d0c00083b0001bfc00078800012380005f200025fc0005680001af80008110001a080009c200020b40009fd000163400079d000114c0006cf00019e0000a5c00025b80008b60001bcc00062a00024c400039f0001d800006680001e20000a010001ce80006ff0002bb8000a3800012300008640001bf00008240001a880008b40001ee400085e0001f200007c40001a480006970001ed0000749000222400072a0001d7c000763
  | 13 => 0x215000077f0002694000a7400021b000070d0002bd00007cc0002250000ac800015ac0008aa00028280009130001f300009170001c3c000a0800022d0000843000229400073b000239800080e00020300008d70002cd80006f80002b4000091f0001bc00007be00020d800078e0002210000807000260400080c00023e800069500026b4000ae10001e20000af0000258400092d000211c000b1a0001a1400077800024e8000992000276c0007b40001e440007780002c3c0008da00026fc00097500028b8000b140001eb800097c0002ec80008e200016f40008b40001d0800081f0002290000a760001ac80009a600025740008a600022a4000a360001fd80007850002624000a2000028dc000979
  | 14 => 0x23200009920002cd4000b450001ff40008050002d700006cf0002454000c270001b50000826000252c00081000019d40008130001fb000092e0002394000bc90001ce400091700023d4000a800001b38000b6100023a4000ac10002e1c0009460001fe400093d000280c00087800022b400082000026bc00091300021340009720002de8000c8e0002548000b3900024680008a80002740000bc6000246c000a1c00027a00008f500024e000075200023bc000a7a0002ea000092000029f8000ae300022a8000a59000216000084a00027800007570001dd800088000023880006d40002830000b4c0001cd00009930002918000a2400025a0000c7e000231000094d000255c000a1e00027f8000996
  | 15 => 0x158c00043c000178400054100013200005010001d5000053000013bc00064d0000c2c0005c100018c80005d6000122800051c000175800056d00018c000057d000113c00061a00018b80005dd000150c0006510001a300004430001e4c000559000167400053500019040005b800016d400056f00015240003be00016f40004bb00015cc00075f00015040007be00016d800064d00013580006ef0000c9c00050a00017a80006980001c4400052c00012d8000523000165c00048f0001c2400063c000167400075f00012200005b9000213c00059c0000e6c0005f100014f400048200016bc00066600014b400061600017d800063300013140005f400018a800049000018800006850001a3800058a
  | _ => 0

private def quotientT0B5 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x19c400081200017300007290001c5c0005c100021280007450001de00007ba0001cfc00069900019fc00080c00013bc0008470001e880007b000014700006960001a400005db00017140005e4000229000074a0001c6800079c000207000061c000150c0007290001bfc00072100022200005a000018400006ae000206c00061d00021b000081e00019c000085b00022b00006d40001f7000069c00013d40007d60001a1000089100019a8000819000177400066b00017dc0005c30001ab40007550001790000811000131c0006350001f000007690001b940004d70001eb00005500001e9000060100015b80005f60001da40006260001ab80005d40001dac0006f300017440008ab0001d7400064f
  | 1 => 0xff400077200017d00005e100019e00007f30001dfc00078100016880006c30001c000006560001cd800068f000188000068800020b800053a0001dc0000642000180c0005c3000183c0007330001d400006080001e680005800001dc00006aa00015a40006560001c400007540001c540007ec000114c00056a00020540003ff000160800073700019cc000947000224c000781000193400051100014a80006cc00017f000082d0001a6000082e00017340004a70001da800041c0001be400059c0001944000964000179800057200021800009cb00010b80007270001b5800052f00018680007850001cb800067b00016a000073500019900005a80001f900005c50001db40005740001af80004e9
  | 2 => 0xee000044e0000f300004b300012fc00032100013ec0002ff000105800043c0000edc0004050000f8400042c00009f800056b00012180003f40000d8c0002dc0000cfc0003080000cd000033f000103800052700010a400040600012400003c40000e800004120000eb40003e000011d400034700012940003af00012140003a900014f800043f0000d080004630001248000369000106800047d00007740003ff0000c480004dc0000fc400040a00009a80002a90000a1000034b0000af000044f0000da40004b00000e0400041600010480003c50000cf800029f00011380002c90000fa40002b40000a200003bc00012100002cb00011100002f400011300003cd0000d2400054700010100003b6
  | 3 => 0x98c0003fe0000b700004560000cc000048c00010b00003c20000b2000034e0000ae00002d20000ef00003400000ef000031e00013f80001a600013f000035a00010080002ee0000f4800048a0000cf8000388000112800020600012400003e80000b8000036a0000e0000046c0000e9800047e0000a000002d000013e80001e80000ad80003740000d280004a600013380004e60000ac000036e00009a00004d20000bc800039c00010400004960000c680002660000ee00002440000f100002180000e1000057a00011c000033800014e00005d200005900004100000dc80003740000bd800033e00010400004860000c780003cc0000b780003b400010f80003700000fc80002e80000d58000304
  | _ => 0

def quotient (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => quotientT0B0 i
  | 1 => quotientT0B1 i
  | 2 => quotientT0B2 i
  | 3 => quotientT0B3 i
  | 4 => quotientT0B4 i
  | 5 => quotientT0B5 i
  | _ => 0

def productCheck (i : ℕ) : Bool :=
  let terms := atRow points 5 2 3 2 i
  decide (sparseDot terms (fun _ => 1 : _ → ℕ)*32 < 67108864) &&
    (sparseDot terms (fun j => borderWord j.val) == 67108864^i+31*quotient i)
end ThinSixB2

namespace TensorBorder
def spanRange (P : ℕ → Prop) (s n : ℕ) := ∀ j : Fin n, P (s+j.val)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem mergeRange (P : ℕ → Prop) (s k l : ℕ) (a : spanRange P s k) (b : spanRange P (s+k) l) :
    spanRange P s (k+l) := by
  intro j
  by_cases h : j.val<k
  · exact a ⟨j.val,h⟩
  · have e := b ⟨j.val-k,by omega⟩
    simpa only [show s+k+(j.val-k)=s+j.val by omega] using e
end TensorBorder

namespace ThinSixB2
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt0 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 0 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt8 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 8 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt16 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 16 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt24 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 24 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt32 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 32 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt40 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 40 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt48 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 48 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt56 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 56 8 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB2

namespace ThinSixB2
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt64 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 64 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt72 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 72 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt80 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 80 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt88 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 88 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt96 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 96 2 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB2

namespace ThinSixB2
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt0 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 0 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt8 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 8 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt16 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 16 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt24 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 24 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt32 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 32 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt40 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 40 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt48 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 48 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt56 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 56 8 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB2

namespace ThinSixB2
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt64 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 64 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt72 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 72 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt80 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 80 4 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB2

namespace ThinSixB2
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt0 : TensorBorder.spanRange (fun s => productCheck s = true) 0 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt8 : TensorBorder.spanRange (fun s => productCheck s = true) 8 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt16 : TensorBorder.spanRange (fun s => productCheck s = true) 16 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt24 : TensorBorder.spanRange (fun s => productCheck s = true) 24 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt32 : TensorBorder.spanRange (fun s => productCheck s = true) 32 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt40 : TensorBorder.spanRange (fun s => productCheck s = true) 40 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt48 : TensorBorder.spanRange (fun s => productCheck s = true) 48 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt56 : TensorBorder.spanRange (fun s => productCheck s = true) 56 8 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB2

namespace ThinSixB2
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt64 : TensorBorder.spanRange (fun s => productCheck s = true) 64 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt72 : TensorBorder.spanRange (fun s => productCheck s = true) 72 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt80 : TensorBorder.spanRange (fun s => productCheck s = true) 80 4 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB2

namespace ThinSixB2
open TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem allWords : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 0 98 := (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 0 48 50 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 0 24 24 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 0 8 16 WordsAt0 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 8 8 8 WordsAt8 WordsAt16)) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 24 8 16 WordsAt24 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 32 8 8 WordsAt32 WordsAt40))) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 48 24 26 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 48 8 16 WordsAt48 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 56 8 8 WordsAt56 WordsAt64)) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 72 16 10 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 72 8 8 WordsAt72 WordsAt80) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 84 (borderWord s) = true) 88 8 2 WordsAt88 WordsAt96))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem allQuots : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 0 84 := (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 0 40 44 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 0 16 24 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 0 8 8 QuotsAt0 QuotsAt8) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 16 8 16 QuotsAt16 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 24 8 8 QuotsAt24 QuotsAt32))) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 40 24 20 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 40 8 16 QuotsAt40 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 48 8 8 QuotsAt48 QuotsAt56)) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 64 8 12 QuotsAt64 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 84 (quotient s) = true) 72 8 4 QuotsAt72 QuotsAt80))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem allProducts : TensorBorder.spanRange (fun s => productCheck s = true) 0 84 := (TensorBorder.mergeRange (fun s => productCheck s = true) 0 40 44 (TensorBorder.mergeRange (fun s => productCheck s = true) 0 16 24 (TensorBorder.mergeRange (fun s => productCheck s = true) 0 8 8 ProductsAt0 ProductsAt8) (TensorBorder.mergeRange (fun s => productCheck s = true) 16 8 16 ProductsAt16 (TensorBorder.mergeRange (fun s => productCheck s = true) 24 8 8 ProductsAt24 ProductsAt32))) (TensorBorder.mergeRange (fun s => productCheck s = true) 40 24 20 (TensorBorder.mergeRange (fun s => productCheck s = true) 40 8 16 ProductsAt40 (TensorBorder.mergeRange (fun s => productCheck s = true) 48 8 8 ProductsAt48 ProductsAt56)) (TensorBorder.mergeRange (fun s => productCheck s = true) 64 8 12 ProductsAt64 (TensorBorder.mergeRange (fun s => productCheck s = true) 72 8 4 ProductsAt72 ProductsAt80))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem rect : CriticalTensor.RectBorder 6 2 3 2 2 6 := by
  apply rect_of_onto points 5 2 3 2
  · decide +kernel
  · apply onto_of_certificate points 5 2 3 2 borderWord quotient
    · intro j
      change TensorRadix.smallDigits 67108864 32 84 (borderWord j.val) = true
      simpa only [Nat.zero_add] using allWords j
    · intro i
      change TensorRadix.smallDigits 67108864 1048576 84 (quotient i.val) = true
      simpa only [Nat.zero_add] using allQuots i
    · intro i
      have eq : productCheck i.val = true := by simpa only [Nat.zero_add] using allProducts i
      simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at eq
      exact eq.1
    · intro i
      have eq : productCheck i.val = true := by simpa only [Nat.zero_add] using allProducts i
      simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at eq
      exact eq.2
end ThinSixB2

namespace ThinSixB3
open TensorRectangularBorder
def newX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0xabb0239
  | 1 => 0x3ce755e6
  | 2 => 0x53372cf
  | 3 => 0x63087d7
  | 4 => 0x13217bda
  | 5 => 0x3657bcf
  | _ => 0

def newY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x1121e60
  | 1 => 0x19f0c8c
  | 2 => 0x1030e25
  | 3 => 0x1a1d513
  | 4 => 0xb9f04d
  | 5 => 0xedb235
  | _ => 0

def newZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x2595a716
  | 1 => 0xc8a3921
  | 2 => 0x373851e4
  | 3 => 0x1c7323a8
  | 4 => 0x207b53b3
  | 5 => 0x986f7e
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x28b7cb4d
  | 1 => 0x16cba6ec
  | 2 => 0x38eede70
  | 3 => 0x238bde2f
  | 4 => 0x29d70fb2
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x16b1
  | 1 => 0x3545
  | 2 => 0x3c6b
  | 3 => 0x3a0b
  | 4 => 0x1244
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0xcfb3
  | 1 => 0x23240
  | 2 => 0x60eb
  | 3 => 0x6da19
  | 4 => 0xdd02
  | _ => 0

def points : Points := ⟨(fun t j => (newX t >>> (5*j))%32),
  (fun t j => (newY t >>> (5*j))%32),
  (fun t j => (newZ t >>> (5*j))%32),
  (fun t j => (oldX t >>> (5*j))%32),
  (fun t j => (oldY t >>> (5*j))%32),
  (fun t j => (oldZ t >>> (5*j))%32)⟩
private def borderWordT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1000001100000400000000000074000000000006000001a000001c00000c00000100000150000068000003000004400000c000001000000a0000028000005000003c00000b0000050000002000005800000e0000064000012000001c00001d000001800000800000680000020000024000017000003c00000c000003800000a000005c000009000002000001e000001c0000150000064000000000007800000e000000c00001d00000600000070000004000004000001800000d000006c000005000002400001b0000018000008000000000000900000000000050000018000000000003c000004000000c0000180000070000003000005c00000a0000038000014000007000001a000000c000013000006000000300000080000140000024000010000005c000014000004400000f0000024000000000006c00001c0000030000012000001c000002000004c00000d000006800001e0000000000011
  | 1 => 0x7800001600000700000180000004000015000000c000003000005800000c000001800000b000006400001000000480000070000054000010000007400000d000002c00000f00000440000120000020000016000000c000016000002000001400000340000080000064000002000004000000f0000050000010000003400001b0000000000019000006c00000b000005800000f000002400000e000007000001500000680000190000054000002000001c000002000004000001e000007400000c000001800001a0000014000015000006c000002000001000001300000300000010000030000011000005c000007000002000001400000100000020000078000017000003800001b0000030000001000003c00000500000440000050000068000003000005000000900000300000100000018000013000000800000e000003c000001000005400001a000004000000e00000600000000000060000006
  | 2 => 0x8000006000007000000f000006c000007000000800001c000000400001c000004800000a000003400001e000004000000d0000050000003000002c00001000000280000030000000000009000000c0000020000014000009000005c00001a0000014000019000007400000c000004c000000000006800000a00000540000090000040000013000000400000f000006800000a000002800001b00000080000120000078000003000007000000a000007400000700000400000070000018000009000005000000000000100000030000068000016000004800000c00000240000000000044000016000003c000009000000400001e000004400000b000001000001c000002c000007000004400000200000180000140000064000007000007400001c000007400000f0000054000017000005c000011000004400001b0000070000018000000000001e000003000001b0000050000013000000c000006
  | 3 => 0x10000000000001400000c000004400001100000040000060000020000004000006800000c000004400000100000500000000000044000015000004c00001c000005800000c00000140000000000040000014000001c00000600000240000130000028000007000006800000c000003c00001e000003c0000170000034000007000002c00001d0000034000014000002000001e00000400000140000008000015000005c000011000000c000003000003000001500000200000190000010000009000004000001e000004400001300000740000070000018000009000002800000d000005000000b0000040000000000002400000c000001000001a000002c00001c000002c00001d0000018000008000003c000015000007000001b000003c00001b000006400000c000003800000f0000000000014000000800001d0000048000005000006400000c0000028000013000000c00001a0000054000011
  | 4 => 0x38000003000000800000a00000240000070000070000004000000400001b00000680000190000064000002000000c00000100000400000150000078000009000001c00001c00000200000000000048000016000003c000005000005c000007000006c00001d000003c00000200000780000120000074000009000005c000008000003000000200000580000140000040000015000002c000015000003400000000000440000080000014000011000000c000004000005800001700000500000030000040000003000006800000a0000038000014000001c00000c000000800000f00000680000030000008000001000001800001d000006c00000f000004c00001b00000240000080000070000008000000c00000f000006c0000190000050000012000004800001300000500000000000010000014000000c000017000001000001c00000440000060000044000017000003000001d0000038000001
  | 5 => 0x6800001700000780000100000010000008000004400001b0000018000015000004c00001a0000014000004000002000000a0000014000018000006c0000120000070000006000000800001900000200000190000064000016000002000000c000005c000011000005c000000000006c0000010000074000003000001c000013000002400000d000000c000001000002c000010000007800001d0000060000012000000c00001000000200000150000028000013000003c00000700000240000070000058000011000002400000c00000000000110000008000012000001c0000100000000000010000004800001a000001c00000c000000c000001000002800001c0000050000018000000c0000100000068000015000002c00001a000001400000d000005400001e000006c00000600000740000140000068000011000007400000e0000044000007000002800001b000001400001a000007800000f
  | 6 => 0x400000d00000100000020000018000004000001000000e000005c000019000005800000b0000064000001000001c00000e000001c00001d000001000001a000007800001b000005800000b000001c00000d000007400001d000000c000011000006800001c000004400000a000002000001c0000054000018000005000000d000006c0000110000010000012000004c00000300000240000010000074000011000000c00001a000006800000a000002800001e00000040000160000000000001000003c0000150000040000002000000400001b000003c00000d000001c000016000007000001d000002c000011000003400001c0000004000000000005400001e000006400001b0000050000004000000800001d000006c000018000005800000f000004000001b000000400001a00000680000090000048000010000000400001600000080000060000044000009000006800000f000001c000016
  | 7 => 0x40000100000064000002000005800000200000400000130000040000014000001c0000100000038000016000002800000c0000048000001000000c00000f000001400001d000005400001a0000028000011000005c0000020000038000004000003c00001d000000c00000a000005400001b00000700000080000060000018000000c000012000004c000002000004c000011000002000001d000005c000001000003400001c000003c0000000000030000003000006400001900000500000130000010000019000003c00000f000002400000f0000038000016000000c000015000002c000010000005400000a000003400000c000007400001d000001c0000030000060000006000004c00000a000003c00000c000005400001b000002c000014000001000000500000300000190000030000000000005c00000600000080000110000038000000000006400001d00000680000190000078000009
  | 8 => 0x58000009000002800001a0000064000008000006000000e000005800000800000240000100000040000018000007400001e000002c00001100000480000050000064000015000006800001100000680000190000014000003000004c000010000005c000017000006000001d000004000001d0000048000016000003c0000180000024000008000002c00001b000002c00000d000002c00000a000005000001e00000580000080000064000019000005000001e000001c000014000000400000a000005c00001e000006c0000140000044000003000005800000600000480000140000054000010000002800000d000001c000014000005c0000190000030000013000000000000c000007800000f000005800000c000001800000e000000000001d000000000001500000440000190000004000010000004800000e000002c000006000000c000016000007400000800000700000040000008000017
  | 9 => 0xc00000c0000070000011000002c0000190000078000017000003400001b000000800001a00000640000040000044000011000007400000d000004000001a000007000001700000540000120000020000013000004800001c000005c00000000000580000040000000000003000005c000006000006400001d000002c00001b0000058000006000007800000b000005c000019000005c00001c000006800000800000580000030000000000006000004400000e0000014000018000003c000014000003800000300000140000140000008000011000004400001b000006c00001e0000054000010000003c0000160000054000005000002c00001e000000c000005000002c000012000001400001a0000010000000000005400000e000003c00001e00000740000060000000000005000005000000b0000074000000000006400000f000006c00000b000004000000000000740000000000054000019
  | 10 => 0x0
  | 11 => 0x380000010000000000007000004c00001a0000024000002000003c000008000002000000c000002c00000a0000058000000000002800000d000000c00000600000640000030000030000011000005000000000000700000130000044000005000004c00001c000001400000e0000038000000000001400000f0000010000011000000000000c000000c00001500000440000180000024000012000007800000f00000580000140000000000006000002c00000a0000018000012000005400000000000140000030000050000018000006000001200000380000140000018000014000001800000f0000014000006000005400000600000180000110000054000014000007400001200000040000170000064000006000003c0000060000010000019000002400000f00000280000040000000000010000003c000001000003000000a000003c00000f000002c00001300000740000190000020000002
  | 12 => 0x3800001b000006800000700000740000040000034000013000002400000900000040000000000030000006000002400000e0000020000004000000000000e000002c000007000002c00000c000004000001e0000008000018000005c00001c000000800001e000007400001000000280000110000028000005000006800001c000002800000e000006800000c00000740000130000014000010000005000000f000006c00000100000180000120000074000014000004800001a0000038000018000004000000e000005c0000010000014000011000006000001100000580000000000028000001000006c0000030000074000008000002800001d0000048000016000006000000f0000028000009000000000001a00000300000070000034000019000004c00001b000002000000b00000380000140000050000011000003c000013000001000001b000005000000d000001c00001e000005400000d
  | 13 => 0x6400000b00000540000050000000000008000005c000008000001400000e00000240000160000020000009000004400000600000700000090000028000004000000000000000000240000180000004000009000007800001b000006400000f0000020000010000000400000e000005c000005000005800000400000480000010000054000011000002c000004000006c00001b00000780000030000010000017000005800000b0000058000000000003c000000000002000000200000600000030000054000002000007400000d000006800001500000180000090000010000004000006c00000b0000038000011000002800000d000003c000002000003c00001a00000580000060000028000015000006000000f0000078000015000002000001d0000004000008000005400001000000440000080000008000003000004c00000e000005800001d000006000001d0000070000003000007400001b
  | 14 => 0x400000040000074000004000007400001d000006c000010000005400001c0000014000015000004c0000060000004000009000007000000c000005c000016000006c00001a0000050000007000007000000a0000014000019000002c000010000002800001b000003000000b000003000001c0000028000015000003c00000a000002c000004000007800000b00000340000070000068000001000006400001d000006000001800000300000040000008000007000003400000500000580000140000038000008000001400001b000005000000b0000024000005000003c00000500000780000150000074000007000002400001a00000700000110000068000016000006000001c0000028000012000006c00001d000003800000c00000540000170000020000013000002c000000000004400000a0000004000000000001400000e000005800001d000005c00001e00000680000160000070000001
  | 15 => 0x14000007000000000000c0000040000013000001c0000080000050000010000005c000009000000000001a000005800000000000640000190000074000019000007800001b0000050000003000007000001c000005c000006000005000001a000003c00000e0000024000001000006c0000160000028000003000006000001100000780000060000068000003000005c00001d000006800000400000380000170000048000001000001000001900000380000030000068000011000002400001c000002c00001a0000044000000000005c00001100000300000080000054000016000001c000004000000800000d000000800000f000000c0000060000078000002000002400001c000003400001d000000c0000040000060000009000004c00000f0000048000004000001400000c000006400001d000001000001400000600000180000010000017000001c00000e000002c000013000000800000d
  | _ => 0

private def borderWordT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x0
  | 1 => 0x70000017000000c000014000000000001a000002c000016000005800001b00000540000150000078000008000004400001800000500000040000028000016000003c00001a000003000001000000600000180000008000007000006000001c000006400000000000040000100000060000008000005000000e00000140000000000034000018000005400000f000006c00001500000100000010000024000011000002000001b0000034000015000006000001a0000034000004000006000001700000000000070000018000013000000000000000000700000090000058000013000002c00001a0000044000017000002400001c00000580000000000024000008000005400000b0000044000000000006c00001e0000028000013000006c0000060000010000003000007800000d000005800000b000002c000010000002800000400000580000080000034000010000006c00000e0000034000017
  | 2 => 0x30000012000005c00000f00000640000160000068000009000000400000c0000004000004000004400001c000005800000b0000038000001000002c00000a000006800001c000006800001d000003800000b00000240000020000048000017000006000000a00000080000050000010000012000005c0000060000034000018000003800001500000580000030000010000011000002400001e000004000000d000006000001600000040000150000078000012000004c00000a000003800001d00000780000190000000000012000003400000d000000c00001d000002000001000000640000140000044000016000006400000f0000064000006000007800000e000005c000015000002c000009000000400000500000740000150000078000014000001c00001000000400000080000078000004000006c000006000007800001b0000008000012000001c000012000005800000f000005c000000
  | 3 => 0x60000014000005000001e000003c00001d000000c0000120000054000008000006c0000180000054000013000006c00000900000380000010000010000019000004000001a0000024000007000002800000c000003000001c000000000000d000007000000f000006c000009000002000000b0000068000014000003c000007000006c00000c000006000001e000005800001c0000070000015000004800000f000006400000c000004400000a0000034000008000001000000f0000010000015000005c00001e000005c00000c000003c00001900000200000190000060000009000000400001c0000028000008000004c0000050000034000006000005400001b0000048000004000006800000b000004c00001b000004000000f000003800000c000004c000008000006c00000b0000010000011000000c000016000002c000011000001400000e0000054000002000001c00000c0000000000002
  | 4 => 0x58000014000003c000003000006c000009000003400001c0000004000005000002800000d000004800000500000440000190000000000000000005800000d00000340000140000018000013000000800001e00000000000110000014000018000001800001a0000010000005000001c000003000004400000d00000280000190000040000013000000000000d0000038000015000000800001c00000740000190000070000005000004400000f0000024000001000003000001200000400000130000018000018000007400001a000000000000f000007400000e000005400001e0000074000008000000400001b000002800000e000003000000f000003400000a00000300000160000000000004000005000001a000006800000e0000008000007000000c000019000005c00000f00000500000040000028000014000004c00001e0000014000004000006400000f0000048000019000000400000c
  | 5 => 0x400000e000004400001d0000000000015000007000000a00000080000110000060000011000004000001300000200000130000018000004000002c00001a000002800000300000640000150000014000006000003800001e0000074000012000005800001a000004400001e000005c000008000000c000006000000000001b000003c0000000000064000007000005c00000e0000008000005000007400001b0000040000002000003c00001a000006c00000b0000040000011000002400001b000000c0000130000038000007000005000000c000006400000d000007400000d000005000001b0000048000014000001c000003000006000000a000001c000006000000000001a000002000001800000100000010000040000000000003000001b0000048000006000001c0000120000028000013000005000000000000740000030000050000003000007400001d000000800001d000004c00001d
  | 6 => 0x68000003000001c00001b000004c00000a000001c00001d000005800001d00000700000060000028000007000003c00001e0000024000016000006400001400000600000000000064000008000006c00001c000002400001a000001800000800000480000130000070000005000001800000e000005400001b0000078000006000003800000e0000030000014000003c000002000003400000d0000050000011000001000001b000000400000b0000054000013000003400000b0000078000015000004000001d00000080000050000008000016000005c000007000003c0000120000044000004000002c00001c000002000001c0000008000017000000c00000500000500000110000058000017000002c0000190000000000012000005400001c000002c000004000002c000017000000000001c0000050000008000001c0000180000030000013000006400001300000680000110000034000000
  | 7 => 0x28000006000000000001c00000780000010000004000008000007400001a0000048000016000002400000d000006c000006000004000001d000004c0000100000008000017000005000000d000003c0000060000050000016000003000000b0000018000009000001400000500000600000080000074000004000005800000e0000054000018000000800001c0000074000004000007000001800000680000160000014000004000000c00000d000004c000011000001800000b000002800001d00000680000150000010000016000001800001a000004c00000f000006000000f00000780000110000044000001000004c00001e0000018000008000000400000e000004c00000a0000038000013000001c000006000005800000200000480000040000074000018000005c000011000000400001a000005c000005000001000000c000003c00001c00000340000000000018000013000001c000000
  | 8 => 0x6000000000000000000150000014000006000004800001d0000030000012000002c000014000000400000600000740000110000060000019000004c000005000002800000b00000600000060000024000007000001000000300000140000040000048000016000005000000f00000740000090000070000000000002400001b00000740000180000000000006000000c00000f000001000000a000003c000003000006000000a00000680000000000034000003000006c00000e00000680000020000010000019000000400001e000005c00000e0000048000007000003400000e000004c000018000000c000018000006800000a000004c00000f000006000000e000002400000b00000440000080000014000006000003c00000d0000040000006000001c0000140000068000019000004800001700000580000100000070000018000003c000018000001800001300000580000140000030000004
  | 9 => 0x3800001700000240000190000068000014000004800000e000006c00000e0000050000018000006400001100000740000000000014000013000000c00000e000003c00000e000003c00001b000007400000e0000024000004000002400000500000300000130000038000008000004000000e000003c00001a0000020000010000000800000c000005c0000150000064000017000002000001600000340000170000054000007000006400000100000240000170000028000009000004c00000b0000000000014000006c0000140000054000011000000400001e000006000001c0000068000006000003800000900000080000100000070000016000003800001b000001400000b0000028000008000004400000e0000044000011000005c00000a0000048000005000003c0000090000010000013000000400000a000006800001a0000070000008000003000000d000003c0000120000014000007
  | 10 => 0x78000005000005000001c000004400000f000000000001e000003c000012000000800000f0000074000010000000c0000120000024000010000002800001d0000034000006000007400000a00000140000160000048000001000003400001d000000c0000000000040000007000000c00000a000004400001b0000038000005000005400000a000004400001a000002000001a0000034000002000002000001500000540000130000018000002000000c000006000003c000001000000800000f0000050000003000000400000900000300000020000078000003000005800000d00000280000010000038000016000000800001c000005400000f00000500000170000010000012000006400000f000003400001c0000048000000000006c00000d000004400001c00000540000150000058000004000007800000e000004c000003000001400001d0000068000016000005800001a000005c000007
  | 11 => 0x0
  | 12 => 0x6c00001a000004c000003000006800001c000002400000a000000400000c0000004000003000004400001500000280000190000014000001000000c000010000005c000010000003c0000180000078000004000002c00001b000002400001a000003000000f000001c0000160000020000010000003800001e000003800000a00000200000120000040000013000001c000016000003000001a0000058000015000002c000019000003c0000140000000000016000002c000011000002c0000180000038000003000002400001a000005800000d000005c00000d000004c0000110000028000000000000800001700000380000150000018000013000002800001c0000008000018000001c00001700000400000040000054000005000004c000005000005000001b000004c00001300000540000040000028000014000002c00001100000640000170000008000019000005400001b0000004000011
  | 13 => 0x48000012000005000000d000000c0000130000070000016000003c00001c0000030000009000002800000a000002c00001500000080000070000060000004000005000001e000003c00000f000003c0000150000000000018000000000000b00000340000170000050000005000006800001c00000000000050000014000008000000c00001d0000000000006000000c0000040000038000000000001c000016000003800000f000004000000d0000068000016000001000000f0000028000000000002c0000110000018000009000006400001c000003c00001b0000060000018000003c00001b000003800000100000480000170000078000016000000c000012000000c000002000001000000e0000030000006000005c00000a0000054000007000005000001200000000000020000060000002000004800000b0000004000005000005400001a000001000000100000700000110000058000007
  | 14 => 0x2c00000c000003c00000b000001c000007000005c000014000007000001c0000060000018000005800000b000003800001300000180000140000014000011000001000000300000540000060000068000006000003c0000160000028000011000002000000500000580000100000010000002000006800000d0000010000018000007400000f000003000000c0000044000004000006000000c000003c00000f000002400001c000002000000b000002c000016000005c0000050000054000008000004c0000050000000000019000001c00001000000600000010000038000019000001000000600000240000090000044000009000006000001500000400000140000048000012000006400001d000001800001a000000800000b000001000001b00000180000150000060000001000006000001d000006c000019000001000001a000001400001e000004000000a00000300000150000060000019
  | 15 => 0x1000000d0000070000006000003400001b000005c00001b00000540000140000010000000000007400000b000006000000000000040000160000038000013000002400001e000004000000e0000070000001000006c000018000006000001c000004400000400000240000040000070000013000007400000a000004000000f00000300000120000014000010000002000000a000000c00001c0000028000014000005c000006000006000001c00000000000110000054000018000004000000e0000050000004000003c000004000007400000e0000020000011000006400000d0000044000001000002400000800000080000190000078000012000005800000e000006400000a00000340000120000078000003000002c000003000006000000b000007400001d000005400000e00000580000130000058000009000001c00000c00000440000000000050000014000003c00001a000002c000015
  | _ => 0

private def borderWordT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x5000001a000005800000f000006400000c00000740000020000004000016000000c000001000005000000d0000024000019000001c0000080000004000002000005400001c00000180000180000044000006000001800000c0000074000010000006c000007000000000001c000001800001800000640000190000034000017000004c0000080000000000008000000c00001a000000000000800000280000090000068000008000002800000000000400000110000004000008000005800000c000002c0000110000054000004000002000001e00000280000040000008000015000000c000001000001400001d000006c00000e0000028000016000005800000c000003c000000000002c000002000006800001d000005800000600000600000120000060000010000002c00001d0000038000009000001000000e0000060000016000000000000b0000048000004000001800001d0000000000016
  | 1 => 0x0
  | 2 => 0x14000005000002c00000700000680000100000054000002000004400000d000002c000019000000c00001a00000200000190000068000014000005c00000e0000078000014000001c000010000002000001b000006400000b0000054000013000004c000004000006000000c000003c000011000005800001d00000680000040000074000012000001400000300000140000180000020000011000007000000d000005c000008000004400001200000440000040000078000017000006c00001900000400000090000044000008000006c00000200000040000190000008000008000000c00000b000007000000e000005c0000180000054000017000006000001a0000054000015000006c0000050000030000003000003c000000000006c0000160000034000003000000c000012000005800000a0000028000011000004c000008000004000001d0000004000011000001400000d0000060000007
  | 3 => 0x20000008000006c00000f0000008000018000005000001e0000058000002000002000001a000001c000014000003c00000a000003c0000090000068000013000006400000b000002400001300000680000190000058000013000005c000005000002400000b000006c000015000005c000011000001c000002000005000000b000004400000000000280000160000060000003000005c0000090000028000016000005800000400000080000050000064000010000003000001e000002c000003000004c00000a0000054000008000001c00001a0000020000000000007400000800000500000050000008000013000005c000000000006800000b000002800001b000006c0000180000044000015000004000001e000006800000b0000070000016000007400001100000400000050000068000006000006800000b0000004000007000000400000b00000680000120000074000014000000000001a
  | 4 => 0x800001c000006000000d00000380000190000024000010000000400000c0000028000019000002000001e000000000000d000005400000000000640000010000038000012000000800000a0000064000006000004400000e000003c000012000001000001e00000140000140000074000017000000000001a0000044000018000004400001800000080000090000004000018000001000000f000002000001c000007000000d0000058000008000004400000000000280000040000028000019000007400000d0000048000019000002800001b0000028000009000005800000600000780000090000070000003000005000000d000006800001b0000060000004000001c00000600000680000180000034000019000001c00001a000005000000d000001c00001700000100000020000064000008000003c000011000002400001b000002c00001200000700000120000000000016000004c00000a
  | 5 => 0xc000018000002c000016000005c00001c0000078000014000002c0000000000024000010000003000000a00000740000000000008000005000000c000004000006c000018000003000000d000004c000012000001000001d0000028000003000003c000008000003800000e000006000000e000005c000011000007000000c0000008000004000003000000f000006800000c000003400000e000004800000f000004c00001c000001000000b0000038000004000007800000f0000044000015000001000000d000000000001b000004c00000c000000400001c000000c000014000007800001b000006400001c0000064000018000000c00001100000580000100000048000005000004c000018000007000000e000001c0000070000024000019000002c000019000006c00000d000006c00001e000001800001a0000034000008000002000001200000240000030000078000019000000000000f
  | 6 => 0x1000001800000480000030000050000011000004c00001d000000c00001a000006000001b000003c0000050000008000016000003000000600000140000030000078000019000002c0000170000020000004000006c00000d00000300000030000008000001000004800001900000180000070000020000015000007000000f00000780000060000004000002000005000000100000140000190000034000007000006c000004000000c0000110000064000007000002c000018000006000000b0000024000018000001000001d0000014000019000000400000b0000064000015000005800000d000001c00001b00000280000140000028000008000003400001e000006000000400000480000120000058000012000003c000016000007400001c000002000001d000007800000e000003800001a0000024000005000007000000e000001c00000d000000400000800000580000120000020000019
  | 7 => 0x78000008000005400000b0000020000016000004800001d0000040000017000003800001700000680000080000038000005000002c00000b000006c000019000003800001400000080000090000054000007000001400000c0000044000003000007800000d00000200000130000044000007000001800000f0000070000001000004800001e000005c000008000002c00001b00000480000100000028000019000005c0000170000060000002000003c000013000004c0000090000038000018000001c0000120000018000012000005c00000e000004c000017000004400000200000200000170000038000015000006c000006000005c000011000006000001e0000068000008000002c000002000004c00001a000007000001c0000078000000000003800000a000004400001b000001c00000a0000064000011000007000000d0000000000005000002000000c000002c00001e000002000000e
  | 8 => 0x6000000b00000640000000000018000014000003800001a0000058000006000001c000006000000c00000c0000078000004000000800000f000005c00000f000001c00000f000001c0000130000004000014000004800000d0000018000004000001400000e000001800001c000000400001a000007800001800000540000140000078000013000004400001b0000044000004000004400000a00000600000140000074000005000002400000a000000000000c000005c000012000004c000006000003400000d000003400000d000006c0000000000060000012000004c00001e000004400001000000780000060000014000018000003000001c000003c00000100000080000100000058000008000004c00001b0000030000005000006800000a000000400001400000040000100000008000018000003c0000000000040000001000007400001e00000000000080000018000009000005800001b
  | 9 => 0xc000007000005c000016000001c00001c000001c000006000007000000c000002000001c00000640000150000048000004000001c000010000002c00001c00000580000180000018000003000002c00001a0000040000014000001c00000a0000070000007000004000001600000640000150000020000009000005c00000b0000068000005000007000000a0000050000000000000800001c000003800000d000007800001d000006c000002000007400000200000280000050000020000008000003000001a0000010000019000006000000f0000050000014000006c00001900000000000170000024000010000001c00001d0000054000015000003800000d0000074000001000005000001e000004c000014000003c000007000000400000f000002c00000f000002c0000180000078000001000000c00001c000004400000300000000000110000078000011000002c00001b000003c00000d
  | 10 => 0x240000000000030000010000006c00000f000005800001e000002400000d000003c000012000003c000011000000800001c00000540000010000048000019000006800001b000004800001b00000080000150000004000003000000000001e0000004000015000003c00000c0000024000013000000800000d0000078000001000006800000d0000038000018000006c00000f00000080000110000060000004000002c00000e0000020000017000007400000f0000010000011000004c0000020000064000013000002400001b000003800000b00000480000010000008000012000002400001b0000020000015000001c0000010000030000006000000800000c0000034000008000003400001b000004c0000040000028000003000002000001b000006c00000600000700000100000038000013000004400000f0000040000001000002c00000d000003c0000000000034000006000001c00001d
  | 11 => 0x7000001e0000024000019000005400001000000480000030000034000017000003400001700000300000060000064000019000004800000200000600000040000058000006000002000000b000002000000d0000068000011000005c0000080000008000014000005400000d0000068000002000004400001a000005c0000110000058000007000004c000010000003c0000130000024000000000000400000a000005000001800000580000090000020000013000006c000000000003400000d000001400000b0000008000013000005c00001e000004400000c0000048000000000002c00000b000000000001e000003000001b00000200000120000078000014000004000000c000002800000600000040000100000038000019000007400001b000002c00000300000040000170000018000012000004c00001c000002400001e00000540000000000014000016000004c000000000004c000013
  | 12 => 0x0
  | 13 => 0x5000001b000004000001b0000048000011000004000001c0000074000004000002c000006000004c0000070000054000018000005c0000020000078000010000005c000006000005000001c00000540000080000078000006000006400001d0000070000015000005800001a000004000001600000740000160000010000007000007800001b000003400000f000002c000003000002c000015000002c000014000002c00000b0000030000016000000400000a00000380000150000054000019000000c000003000003400001b000007800000d000006c000001000005400000e00000140000020000060000003000006400000100000100000070000044000004000005c000019000000000000500000780000180000050000012000007400000c000001800001c000007800000e0000018000012000000c000001000002400001d000002c00000e0000014000014000005c00001b000003800000f
  | 14 => 0x24000013000005400000c000002000000f000007400000c000001000001d000005c00000d0000010000002000005c000012000002400000d000007800001b000000000000c000004c000000000002800000700000300000060000044000010000000c0000180000068000000000001000001d000007000001b000006c00001a000004800001a000001400001d000002c000015000001800000a000004800000c000002000000700000340000120000040000003000001c000006000002000001d000005800001c0000044000004000002400000d00000040000040000074000013000002c00001d000004c000004000004c0000150000010000015000006000000900000240000190000060000004000001400000c00000300000180000068000011000003c00000e00000340000110000014000005000002800000a000006000001c0000078000017000005c000003000004c000004000000000001b
  | 15 => 0x1000000c000004400000a0000004000011000001400001800000140000140000018000001000000800000a000000800001a000007400001d0000030000009000005c000002000001c00000e000002c000001000004800000b000005800000e000000800000b000006400001e0000020000000000003000001100000440000010000068000001000000000000a0000050000004000004c0000000000034000007000006000000f00000400000090000044000015000005c0000160000000000002000000800001b000005c000008000001800001b0000048000009000001000000900000740000140000064000008000003800001d0000028000003000005400001d000000c000004000000c0000110000048000001000002400001d000005800000a000007800000200000480000190000020000018000006c00001b00000680000060000044000012000005000001a00000340000190000038000014
  | _ => 0

private def borderWordT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0xc000019000004c000017000006400001e000001000001a00000480000050000074000011000006000000f0000070000006000000000000a00000780000050000068000008000004400000f0000074000007000005c000004000002400000f000001400001e0000010000002000007000000b000006000000e00000500000020000078000004000004800000e000005400001c000005c0000120000054000013000001800000d0000028000006000003000001000000580000190000058000013000003400001c00000400000100000044000014000003000000900000100000040000040000011000002c0000080000064000013000007800000b000007800000d00000140000040000010000009000003c0000020000024000015000001c0000170000070000015000000c00001c0000030000009000001800000900000380000110000008000004000005c000009000003c000010000004000000f
  | 1 => 0x3800001c000004c00001700000340000100000004000001000002c00000d000001000000c00000440000040000054000001000005c000006000002c00001e0000060000010000000800000f0000000000016000003c00001b00000440000020000050000010000006c00000b00000040000050000038000006000006400000700000200000100000004000017000002c00001400000580000140000018000007000005c000000000003c00000e000004800001c000003c00000d000000c000016000001c00000e000003000001800000700000010000020000000000001c00000a000004c00000f000000c00000e0000038000010000002400000e000002c00001c000005000000700000740000190000014000001000003000000c000004400000a000003000001800000380000070000000000012000003c000018000005000000e0000058000002000006400000a00000040000100000014000008
  | 2 => 0x0
  | 3 => 0x34000009000001c000006000002c00001c000003800000a0000054000010000004000001d000005c000006000002c0000040000054000014000005c00000e000003c0000080000078000011000005c000003000003800001e000001000000e00000280000170000070000005000005c00000900000740000160000048000011000006400000c00000640000100000024000014000003c000013000007400001e0000038000018000000000000f0000020000015000005c0000170000074000010000001c000000000005c00000d000004000000a0000068000003000001c00001d0000040000007000001800000b000003400001e000004c000019000005c00000e000006000001d0000014000015000006400000a000001800001a0000048000003000003800001d000005000001a000007800000e000001000000e000003c00000c0000040000014000002c00001e0000078000015000003c000018
  | 4 => 0x3c000014000002000001e0000058000008000005000000d0000074000006000002c0000170000018000012000002800000500000480000150000034000019000002000000f0000004000007000006000000f0000000000010000002800000e00000240000170000038000012000001c0000170000048000009000000c000013000005c00001e000004400000a0000014000002000001000000f000002400000b0000078000011000001000000200000240000180000060000002000007800000c000003000001b0000030000010000007400000200000340000050000050000019000001c000007000001c000007000000c000005000000000000a0000050000011000002c000000000005c000016000006800000e000003800000c000002000001e00000680000070000054000012000004c00001c00000100000190000058000015000007800001e000000400000c000005c0000000000058000004
  | 5 => 0x3000001c0000044000003000000400000f00000280000180000048000015000002800000c000002000001800000380000150000018000012000003800000d0000004000007000003800001e000005400001900000200000170000064000010000005c0000090000048000011000006c0000150000014000014000002c00001500000340000140000044000011000001800000d0000010000007000003400000c000001000001a000007800001d00000340000120000040000000000003c000017000006c00000d000005c000015000007000000c000004c000015000001400000d00000640000010000058000011000001400000a0000044000005000000400001a000002c00000800000100000020000004000005000002c00001b0000054000018000002c00001d000007400000a000000c000009000004c000015000006800000600000480000160000020000010000000c0000040000014000016
  | 6 => 0x4800001d000001c00001a000001400001100000540000000000034000002000000c00001200000400000160000018000009000000400001e0000024000010000004c0000100000000000001000002400000e0000044000018000002c000014000006c00000500000740000120000050000002000001400001d0000018000019000005800001d000006400000b000003400000d000000c0000160000040000013000006400000d000006000001d0000024000011000004000001a000005800000c0000024000012000006000000d000004c000015000005c000012000005c000011000000c000011000005c000005000002400001d0000050000015000002000000700000080000000000008000016000004800001a0000024000007000006800000a000004800001d000005800001a0000034000014000003800001d000005c000015000003000000f000001c00000a0000028000008000000800000d
  | 7 => 0x24000001000002c00001d00000140000070000040000001000001000000a000006c000019000000400000a00000040000190000054000017000006000000000000280000130000024000019000004400000f000000400001c000006c00001e000003c00000800000000000120000038000008000001c000012000001c00000e00000600000050000050000015000005800000b000006c00000c000003c00001d000003000001d0000060000014000003800000900000640000110000038000006000004c000014000007400000100000140000150000004000011000002800001a0000068000002000004400000f0000074000012000004c0000000000020000005000005800000a0000050000008000003c0000040000000000016000001400000c000006c00000900000740000130000050000000000000400000b000004c000019000003c000012000006400000200000400000040000054000013
  | 8 => 0x48000009000002000001a0000040000017000006000000900000040000000000038000018000004000000d0000058000011000006000000f000006c000018000004800000e0000054000016000000c00000a000002c000005000001c000001000006400000e00000680000050000020000005000004000001e000004c000013000005c00001a0000068000001000000400001800000240000110000068000004000005400001100000500000130000054000013000005c000003000004c00001c000003000001c0000064000002000004c00001900000100000120000024000014000002c000014000006000001c000002000000f000006800001d0000038000008000003c000002000000c00001400000100000080000064000019000002c000019000000c000006000000c000011000004c00000e0000054000010000000000000f0000060000003000002400000700000400000010000030000008
  | 9 => 0x54000005000005400001e0000060000004000005c0000080000028000017000004c00001b000006400001b000006000001e000001c0000170000060000007000000000001c000002400000d000007800001e0000024000016000000c00001d000000400000300000100000090000048000016000005000000700000140000020000014000009000002800001a000003000001d000001800001e0000054000004000003c0000070000004000000000006c00001500000540000050000034000006000000400001a000005c00001e000003c000013000006400001000000500000020000010000010000005c000014000003000000d000000c0000090000034000015000002c000012000007800001d0000078000001000005800000e000006000000400000540000190000038000019000001400001e000000c00000f000001c000005000003c000013000002c000012000000400000d000004800001a
  | 10 => 0x800001b000001000001300000340000050000038000011000000c0000170000044000011000006c000015000007400001d0000010000007000006c000004000001c00000f0000008000018000000000001b0000038000012000002c000008000002c000018000003000000d000005c0000110000064000013000004c00000d00000600000140000054000010000000c00000b000004400000e000004400001c000002400000c0000018000011000001800000800000300000030000014000005000004400001b000006c00001e000002400001000000400000010000060000008000005000001d000002000001e00000540000130000000000017000006800001c0000010000013000007400000b000005c00001300000680000020000034000002000002000001c00000040000140000050000008000007000001a000001000000c0000014000006000002400000900000700000010000004000004
  | 11 => 0x54000012000001c000001000006c000007000001c000018000004800001c000006000001d000002000000e000006c00001a0000058000011000001c00001800000180000080000000000017000004c00000c000002c000012000003c000013000002800000b000000800001b000002800000f000004400001b000000800000c000004c00000c0000030000002000003c0000190000024000011000002c00000a000002400000c000003c000014000000c00001500000080000150000014000013000001400000a000006c0000180000040000012000001800001b000001c000007000003c000018000001c000016000005800001b000002c000009000004800000a000002c0000080000048000001000003800001700000740000130000024000004000003c00000c0000018000004000000000001c000005800001a000004800001a0000034000014000006c0000120000038000015000003800001d
  | 12 => 0x20000010000002000000e000005400001d0000034000003000000800001700000700000140000024000014000007000000000000080000030000010000006000002c0000040000048000000000007800001e00000580000190000060000019000004000001c0000010000016000004c0000180000074000001000002c0000010000034000012000007400001b0000074000012000005c000012000004c000000000005c00001e000005c00000b000002c000006000007800001800000240000120000024000015000002c000019000005400001a0000008000006000004800001c00000600000130000030000014000005c00001e0000040000012000002000001c000006000001b000003c00001a0000028000012000005c000019000000c000010000005400000f00000440000180000060000018000003800001800000500000060000064000012000003000001400000700000190000030000019
  | 13 => 0x0
  | 14 => 0x6000000400000600000180000028000019000000000001b000005c000007000001000000c000006c0000010000004000018000002400000300000540000120000058000006000004c00001b00000480000190000070000014000005000000f000007800001100000380000000000038000007000001c000007000002400000a000001c000014000000c000014000006000000d000005c000001000006000001800000300000050000028000006000006400001d000002c0000040000000000010000004000000e000002c0000100000070000008000001800000f000007800001c000004400000c00000700000000000004000014000006c0000130000018000009000006400000b000006400000a000006c0000170000018000006000002400001b0000044000002000003800000c000004800001900000780000070000008000012000004c000001000004c0000130000064000014000007800001e
  | 15 => 0x70000007000004000000a000000800000d0000050000010000006c00000e00000500000050000074000015000007000001000000600000020000070000011000003400001b000007800001a000006400001c000007800000a000001c00001e000003800000a0000058000010000000000000f000000c0000090000078000014000003400000b000006400000c00000540000050000040000002000002c00000e000005800001e000003400000d0000060000007000001800000d000002c000007000006000001700000100000000000068000013000006400001b00000600000080000030000015000005000000b000005800001a000003400000a0000040000017000001c000011000007000001100000100000110000008000010000001000001d000005800001e0000058000014000002c000010000007400001800000240000130000020000014000005800000700000780000190000034000011
  | _ => 0

private def borderWordT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x3400000e000005400000f000006000000c0000068000017000003000001b000002c00000c0000034000009000006800001c0000054000019000001c000001000002000000d0000044000002000001800000a000005c00000c0000018000017000001800000900000240000020000020000000000004c0000150000074000016000004400000800000240000020000068000017000002800000f00000140000080000030000014000001000000a000003800001e00000500000100000054000002000003000000a000001c000001000000c00000f000003000000a0000004000002000001800000f000000400001d0000034000010000002400001b00000140000130000048000002000006800000f000001400000e0000048000010000006c00000e00000300000180000000000016000003800001d000005c000010000007000001a000006400000d000005800001200000400000000000034000000
  | 1 => 0x2000000a00000680000090000018000018000005800001900000500000170000078000001000000800000800000600000110000034000004000000800000f0000070000016000004400000f0000050000005000004c00000b000005c00001c000001800000a0000008000001000002000000e000007800000000000040000050000048000016000007800000a000001800001d000007800001700000140000180000060000003000006800000800000140000010000034000000000000400001d0000070000011000006000000e000007800001400000000000130000048000012000006800000f00000480000130000010000014000002400000e00000200000040000034000010000005800000b0000000000010000005800001d0000050000010000001c0000140000020000012000002800001c0000030000010000001c00000500000340000080000070000017000004c000013000004000001b
  | 2 => 0xc000008000001400001000000600000000000008000018000007800001b000006400000d0000020000007000005c00000e0000058000002000001c00001b000006800001d000003800000e000006400000d0000048000003000004800001300000680000180000070000005000002c00001b000001c00001b000005c00000e0000064000019000004400000d000005800001700000380000180000040000004000002800001d000006400000a000001c00000a000004000001e0000028000017000006800000d000006400000200000400000190000000000016000001c00000f0000024000013000006c0000160000058000003000001c000012000003c00001d000005c0000010000040000003000004c0000080000028000009000003400000a0000068000014000000400000d000006c000015000004800001d000005c0000110000028000000000004c000000000002c0000030000044000000
  | 3 => 0x0
  | 4 => 0x180000020000070000017000004000001e000007400000100000740000120000054000013000006c000003000002400000e00000580000000000030000012000000c000010000002400000b000003000000b0000040000007000004400000d000005800000f0000034000015000003c00001e000005000000c00000700000180000018000018000005000000a000002400001e000002400000000000040000040000070000005000001400001c000004000001d00000740000040000030000016000003400000a0000000000014000002c00000d0000004000004000005000001a0000024000019000002800001d000005800000d0000018000011000001000000e000004800000a000006000000b000006c00000f000006000001b000007400001800000100000170000034000008000000800000a00000300000190000074000006000003000000c000002000000a000000800001e0000024000016
  | 5 => 0x48000002000001c00001a0000068000004000003800001c000007000001d000002000000c000007800001c000002c0000090000004000004000004400001800000000000090000078000012000003000000b0000064000007000002000000700000400000020000040000005000001c00001200000580000080000050000003000000400001a000000000001800000640000090000000000002000004c0000180000050000006000003c000016000003c000003000002c000014000006c00000a0000034000000000000800001c00000680000100000038000019000001c00001e000003c00000d0000038000006000007800001b0000058000007000006800000f000000c0000190000078000012000005800001d0000018000004000002400001d0000030000015000002800001c000003c00001000000100000130000010000016000001000001b00000300000030000068000001000006800000f
  | 6 => 0x68000002000001000000e000004c0000030000010000013000004800001d00000500000060000020000019000003800001b000002400001c000003c000014000007400001900000440000120000014000007000004000000d0000078000014000005800000b0000034000003000003c00001a000000000001a000007000000d000001c000014000004400001b000002c0000040000068000001000002800001100000500000000000054000007000003c00000f000007800000b0000000000003000003000000900000440000190000078000001000006800000b000005c00000a000000400000d000003000001700000180000080000000000011000001c0000030000060000019000006800000100000100000060000014000017000003c000018000004800000d000005c000007000003000000900000300000070000020000019000005400001d0000038000016000005c0000090000078000000
  | 7 => 0x78000014000004000000b000005c00001800000780000120000040000000000004800000c0000024000000000004c00001400000580000100000018000003000003400000f000000c00000200000140000050000070000010000006800001c000003800001000000780000140000014000013000000800001900000540000170000044000019000000c00000a000000000001b00000500000020000038000009000002800001300000780000140000008000011000003c000015000001800001400000680000030000024000014000003000000b00000100000020000004000018000003c000003000004400000e000005000001d000003400001700000480000190000074000003000006800001100000300000040000030000012000005c00001800000600000140000034000001000007800001900000740000120000070000012000002c00000900000280000120000064000010000001000000d
  | 8 => 0x2000001d0000000000018000000800001a00000500000100000024000015000000c00000f000002800000b0000074000006000006c000008000001c00000700000300000070000048000007000004000001e000004000000f0000060000011000005000000a00000680000160000044000005000006c00000c000001c00001c000003c00001e000002c00000500000200000130000034000003000004c0000050000070000009000000000000d000003c000006000005800001d0000020000011000006000000900000640000020000064000004000006000001b000005800001200000640000150000044000012000003000000000000000000030000028000014000001000000e00000700000130000024000012000004400001600000540000190000010000016000006c000013000002c00001300000040000090000000000014000003c0000010000048000018000007400000b0000064000003
  | 9 => 0x1c000001c00000b0000040000007000006000001e000001800001e00000040000120000028000019000002000001a00000440000020000050000001000001c00001c0000078000011000002800001e0000000000013000006400000200000400000000000024000006000001000001100000100000090000064000014000004800000b00000580000070000014000002000004000000b000007400000600000480000100000054000005000006c00001b0000040000006000003c000003000003800001e000007000000c0000020000009000002c000012000004c00001900000040000100000028000009000000400001a000005c00000d000000c000018000003400001b000000800000a000005c00001800000180000100000020000010000001400000c00000580000040000020000016000004c00001d000006000001e000005800000500000300000010000014000002000005c00001c
  | 10 => 0x40000020000078000019000001c0000050000060000009000002c00001d0000010000005000007000001e000000000000900000140000000000040000003000001c00001c000000400000c0000054000016000000800001d000001c00000a000003c00000f000004c000006000001800001e00000200000120000034000000000002800001100000780000070000028000015000002c0000090000024000015000001000000b0000034000017000003800000f0000018000000000007000000d00000240000180000024000008000006c000008000007000000500000100000060000034000018000000c00000500000700000150000014000017000006400001b0000024000012000005c000012000002000000000000300000180000024000016000000800001900000500000150000054000002000003000001a00000340000090000044000016000001400000a0000070000010000001800001c
  | 11 => 0x4c0000170000064000011000005000000e000007400001d000007000000f0000078000010000002c00001500000540000170000044000017000003c00000e000005000001b000004800001100000340000080000058000009000005800001e000003000000500000380000060000068000011000006c00001e000005800000100000280000030000010000015000000c00001e0000054000017000005c0000090000038000014000003c00000a00000380000020000018000015000006000000a0000014000013000006c000001000006c0000140000030000010000003c00000d000001c00000d00000380000130000068000010000005800000b000003c000003000002c000007000003800001c000004000000e0000070000018000000400001b0000034000006000003c000008000001c000000000001c00001500000480000090000004000012000004000001b000001800000a000002c000018
  | 12 => 0x400001e000006000000d000000c000002000005000000a0000074000009000000800001d0000034000001000002c00000a0000078000000000005c00001d00000780000030000040000000000004c00000b000003400000f00000580000170000028000012000004000000d0000070000009000006400000f000006c00001d0000070000007000006000000a000000800001a000000c00001e00000100000010000044000013000000800001c00000740000010000058000008000004800001c000006000001100000380000130000058000012000000c00000200000140000140000024000017000001800001d00000680000140000078000016000001400001000000640000070000078000011000007400000f000004c0000060000014000011000002800001b0000004000015000003c00001e000002400000200000700000150000074000001000001400000f000005800000f000006400001c
  | 13 => 0x3400001a000006400001a000000c000005000000800001b000000c00000f00000380000110000020000002000006400001c0000040000003000002400000c0000054000010000006c00000a000002000000e000002c00000b000002800001800000680000090000040000011000006000000c000002400001900000640000170000018000006000000800001400000740000000000008000003000000000000c000007800000d00000240000140000048000019000003c0000130000048000008000000800000f0000064000015000000c0000070000060000000000000c00001a000003c000007000007800000d000003400001e000004c00001e000002000001d000002400000c00000000000050000038000008000002c000014000000400001a000007400001d0000010000010000002c000010000001400001c000003c00000f000000400000e00000280000130000044000016000001c00001c
  | 14 => 0x0
  | 15 => 0x6400000f000003c00001700000700000160000018000003000006c00000e000003c000015000007400001d000003c000001000001400001a000002000000a000004c000012000001c0000060000000000017000006800001700000280000120000034000015000004c00001c000002000000d0000048000017000006000001e000007800000f0000044000002000004400000400000200000010000070000019000004000000b000003c00001d00000540000040000058000001000003400001b0000044000018000003400001600000700000160000030000009000000c000014000006c00001c000006800000e00000640000090000060000002000002c0000110000044000018000003000001a00000280000150000074000000000000400001e000006000001d0000010000018000004400000c0000054000002000001400001c0000078000011000003000000800000400000180000020000008
  | _ => 0

private def borderWordT0B5 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0xc0000140000074000011000006000001e000001400000b000004800001d00000740000030000064000008000004800001d000000800000f000003c000000000002c000000000001400001e00000700000010000004000005000004400000e000006c00001e000006c0000160000054000003000004000001a000004c000011000006400001a000007400000c000004c00000000000540000130000014000011000005c000012000007400001a0000078000003000001000000800000540000030000014000007000000800000f000003400000d000004c000016000005c000019000006c000019000007000001a00000400000100000068000014000006400001c00000100000110000024000018000004c000008000001c0000030000074000003000003000001c0000064000003000007000000500000680000000000028000004000006c00000f000005800000c000007800000c000000c000013
  | 1 => 0x4c00001a000004400001900000140000140000068000016000004000000c0000004000001000007400001c000002400000c0000030000017000005000001c000006400000000000380000070000050000003000006400001c00000500000190000004000014000005400001d000003400001d000000c00000e000006800000a000005c00001a000006c000013000001800000c000000000000f000001800000a000002000000f000001c0000150000000000007000001000000f000006000001c000004c000000000001c00000300000400000120000068000005000007800000a0000014000004000007400000400000400000140000058000007000004000001a000005c000002000000c0000180000050000008000005c00000a000002c000003000006000000b000002c0000140000054000009000006c00000700000300000120000000000010000002400000e000003400000d000004800000a
  | 2 => 0x30000003000001800001a000005400001e000002c000010000007400000e0000064000016000002800001c0000064000008000005c00000a000000c000007000002c000019000005000000e000005400001c000005800000b0000018000017000001800001b0000068000009000000000001b000003c00001e0000048000017000002400001a0000034000018000006800001a0000038000008000001400000200000100000030000044000008000000c0000140000058000003000007800001900000080000180000068000014000002c00001a000006800001b0000068000017000005c0000180000050000005000005c00001d000003c00001d000000000000f000003c000012000006000000f000001c000005000000000001300000000000060000024000013000007800001c0000010000005000005c0000040000018000012000002800001c00000700000130000008000015000004400001b
  | 3 => 0x2c0000080000010000007000002c00000e00000740000180000068000019000002400001d000005800000c0000060000000000006800001c000000400001500000040000010000020000019000002400000a00000700000100000040000019000006000000f000001c000005000003c00001400000340000030000014000011000005c000000000003c00001800000100000110000018000019000005c00001200000080000080000068000000000002400000d000003400001d0000058000014000003c0000130000034000008000002800001b0000078000013000005800000b000002c0000070000064000018000001800001d000005800000c000001c000010000006c00001d0000058000014000006c000005000006400001d0000028000019000003400000f0000004000015000003400001c000001c00001b0000010000013000004c0000010000018000002000004400000f000003c00001a
  | 4 => 0x0
  | 5 => 0x2800000f000007800000d000005000001100000480000030000024000003000005800000700000400000170000078000000000006800000d000001000000b0000064000011000006000001000000640000120000008000015000005000000d0000030000005000002000000d0000058000015000007400001d0000000000019000000c00000e0000048000005000002c00001b0000068000004000005c00000800000740000150000024000015000006c0000190000058000017000001000001e00000640000050000048000006000000c000006000006400001400000240000050000004000018000000c000017000004800000e0000004000015000005c0000180000018000004000004c00000b000004000000d000005400001d000000400000d000001400000900000580000070000054000016000001800000300000580000110000044000013000004c000009000001c00000a0000004000013
  | 6 => 0x5400001c000005c00000e000000000000000000280000100000070000013000006c000018000001c00001e000000400001a0000070000009000001800001700000180000060000064000003000000800000a000004800001e0000068000002000006000001a000006c00001d000000c00001700000000000090000020000007000000800000f000004000001e00000600000170000058000004000002400001a000005c0000130000038000012000005400000b000002c00001b0000000000011000000400001d0000014000012000003c000012000006400001800000540000010000054000007000004c00001d0000068000016000006800000a000006800001e000005800001b000003400001e00000040000150000038000017000007000000f0000030000000000000c00000f000007400001a00000280000140000000000019000004c000012000003c0000140000070000008000007400001e
  | 7 => 0x34000004000000400001b000007400001e0000024000010000002c000017000004400001500000280000180000068000012000002c00001c000000c000008000000800000f000000000001d000002c000003000003000000c00000600000120000074000012000002800001a0000004000019000005c00001e000002c000001000003800000100000280000020000034000006000007000001d000005400001d0000054000014000007000000b00000040000180000040000013000000c00001a000000400000d000002c000018000000c000001000006c000015000006c0000170000054000001000002000000a0000028000009000004c00001e0000034000002000005400001a000005400001a0000020000014000003c000012000007000001c000003000000b000001800000c000004c000013000000c0000060000010000012000001800000c000000000001c000003400001d0000014000012
  | 8 => 0x20000015000000c0000140000040000002000001400000b000006800001a00000440000150000010000001000006000000a0000020000001000001400000b000006c00001200000380000020000004000003000003800000a000004c000004000004800001c000004000001a0000068000013000002000001d000003800001400000700000000000030000017000004c0000050000064000010000002800001d00000280000060000060000008000000c00000300000780000130000064000007000005400000f000001c0000150000014000017000003c000012000005800000d00000300000000000018000002000003000000500000540000110000044000006000001c000016000000c0000170000060000016000003c000006000006c000013000004000001e000000400000d000002000000c00000000000170000048000007000001000000d00000300000120000060000004000006800000e
  | 9 => 0x4c0000050000058000019000006c000017000003000001e000005000001900000500000040000078000001000001c0000120000058000011000003800000c000002000001b000003000001e0000018000007000003400000e0000060000017000007800001e0000004000000000002800001c0000078000013000004c00000a0000058000015000000800000b000001000000f0000038000006000004800001100000700000030000014000006000002c0000130000064000017000002400001a0000078000014000002400001c00000400000030000054000016000003800000d0000070000004000006c00000b000004c000017000005400000a000001c00001d000004000000b000007000000b000005c0000020000040000006000003c00001b000003000001000000240000010000074000015000003000001a000005c000013000002000001e0000034000013000002c000010000002000001e
  | 10 => 0x2c00000e000002c000015000001c00000c000000400001d000007800000800000080000060000044000001000002c00000c0000040000018000001800000600000140000170000018000009000001800001d0000068000005000002400000a0000040000000000001000000800000040000180000034000011000001800001d000006000000c000001c00000f000001000000800000280000020000028000007000007000000500000780000070000078000010000002000000c000006400000c000000400001b0000078000008000006400000b000003c000006000001000000f0000070000005000001000000f00000680000060000074000016000004800000b0000008000012000006c00000b0000068000011000003000001700000180000000000040000009000002000000e0000024000019000002c000018000000000001d000000c000015000007400000d00000400000040000024000014
  | 11 => 0x5800000700000440000100000020000016000001c00001d000005800001a0000060000004000003800001900000040000080000000000016000003400000300000740000020000068000000000001800000e00000640000130000070000007000001400000200000440000110000000000003000003400000b0000034000013000001c0000100000008000016000006000001700000580000170000074000004000005400000b000004c000015000000800000f000003800000f0000044000005000002400000e00000700000160000054000002000005c000006000003800001c000004800001400000400000140000058000019000005000000d0000044000016000003800000b000006000000b000001800001d000004000001c0000014000006000001000000a00000180000020000030000007000000000000c000002c000011000003c00001300000380000090000020000008000004c000013
  | 12 => 0x2c000006000005800000b0000000000012000000400001e000002400001d0000004000000000003800001a0000048000008000007400000d00000780000000000064000000000004c00001800000340000080000028000014000000400001900000040000110000010000003000007000000b000001c000005000005c0000030000038000011000003000001b000001800000b000005000001b000000000000e000000c00000f000004400000200000040000100000078000012000003c00001c0000004000008000006400000500000740000190000078000009000006000001b0000050000016000001400001a000005400001e0000060000015000001400001600000440000060000064000011000003800001900000500000130000010000019000003400001e00000700000170000078000003000006800000f000000c0000140000070000007000001000000e000005800000f000000400000b
  | 13 => 0x2c00001000000480000180000000000015000001c00001c0000060000009000002c000001000001c00001e000002800001300000540000080000068000010000002c000006000002000000400000600000120000054000016000002800000a000003000000b0000060000017000004000001800000580000010000060000007000005000000b000002800000f000005000000d0000034000011000004c000012000001c00001c000000400000600000600000030000038000016000003000001d000000c000006000001400001e000005c000001000006400000f000004400000000000540000030000024000012000003c000003000001c00000e0000004000006000000800000900000080000050000068000019000006c000002000003c00000a000006c000018000002000000f00000200000100000044000019000007400001c000001800001b000005400001300000640000090000020000006
  | 14 => 0x2c00001e0000044000019000004800001e00000280000050000058000013000002800000400000340000030000048000016000007800000e00000280000080000064000015000001c00001a000003c000012000001c0000070000018000007000001400001a000004800001200000180000110000068000006000000c000010000003c00001d000004c0000110000014000001000002c000011000001000001b000003c000010000003c00000d000006800001500000000000190000048000016000006c00000f00000500000180000044000016000000000000e0000034000015000006800000d000000c000002000005800001400000580000020000048000003000007000000d000005c000002000003c0000040000044000003000004400001d000005000000f00000740000110000010000008000004400000f0000028000002000002000000c0000030000007000005400001a0000070000012
  | 15 => 0x0
  | _ => 0

private def borderWordT0B6 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x34000013000003400001800000040000170000014000005000005000001a000002c00000e000005000001d00000140000010000014000002000007000001800000380000150000054000006000006400001200000400000010000008000004000003000000b000006800001b000001400001b000005400001000000480000050000004000008000003000000d00000140000060000024000012000007000001500000380000110000074000011000006400001b000003c00000e0000038000013000005c000007000002c00001c000005800001c000001c000019000002c000001000002000000b000002000001a0000054000003000001400000e000001800000d000006800000b00000700000180000020000002000007000001300000780000020000010000015000000000000f0000050000013000004800000800000380000190000014000016000002c000004000003c00001e0000068000017
  | 1 => 0x6000001900000140000040000048000013000001000000a0000014000006000001400001d000001800000b0000060000007000003c000000000006800001600000340000180000020000003000002c0000170000064000012000001000000d000000800001b0000048000000000000800000c000004c000010000002c00001e000007800001200000180000170000078000011000001c00001b000007800001d000002000000500000540000190000048000005000003c00000800000440000010000030000016000003400000f00000180000070000028000018000005800001e0000020000010000004c0000190000004000002000001c000001000006c0000050000014000010000005400000d000002c00001b00000640000080000018000010000002c000003000006c00001c000007400001000000740000190000038000001000006c000011000000400001400000180000140000024000009
  | 2 => 0x1400000f000002800001d000002c000011000006000001a0000054000016000005000001a00000200000020000034000001000007400000e000002c00001b0000018000005000000c000012000002800000e000003c00001d000004c00001800000040000060000054000010000002000000e000001c000015000002800000800000440000000000000000014000002c0000150000014000012000007400001e000004400000700000240000130000044000009000005c00001a000003800000500000740000020000044000007000005800001e000000400001400000740000080000014000010000001c0000060000008000006000001c000003000002c00001800000700000130000010000006000004c000014000005000000f00000100000060000074000017000007000000e0000008000006000005c00000d0000050000006000001400000b000005c0000030000028000018000003400001c
  | 3 => 0x5400001b00000200000160000040000015000003c00001b000006800001c000004400001800000080000130000060000019000005000000e00000280000060000070000007000003c00000f000003c00000200000380000100000054000004000004c0000050000050000003000000400001e000000000000c000004c00001e0000008000012000004400000b0000038000019000001400001d0000004000003000005400000a0000020000007000002000000d0000040000009000006000000c000005400001e000007400000e000004c00001e0000068000019000003400000d000000c000019000002c00000e000004c000016000006c000007000007800000b000006c0000020000038000005000006c00001d00000240000030000038000017000002c000004000001800001e0000004000006000005800000f000003c00001a000007400000b000006800000d00000440000180000030000002
  | 4 => 0x0
  | 5 => 0x700000130000008000016000006400000100000400000090000048000005000006400001b0000038000004000005000000a0000034000012000006400000d0000000000018000001400000c000000c0000090000050000018000000c0000040000060000011000005c000010000000800001e000001000001a000006400001700000700000150000004000005000006c000017000004400000d000003400001a000006000001d0000028000009000003800001800000680000050000060000003000000c00000f000003000000e0000068000000000000c00001e00000680000010000010000002000002c000000000005c0000130000074000015000001400001e000001c000007000005800000b000007800000200000500000070000050000006000006c00000e0000060000002000005000001d000004000001800000000000120000064000000000000c000005000002400000b000001c000007
  | 6 => 0x1c000008000007800000a0000034000006000006000001a000003c000019000003000001900000300000120000020000015000001400000c000001400000e00000040000050000020000016000001c000005000005800001e0000018000003000000800000f000002400001c0000050000019000003c00001700000540000040000038000014000003400000e0000070000000000006400001d000001c0000180000050000001000000400000f0000000000010000000c00000c000001400001c0000050000000000007400000e000001800000e000004800000d0000068000018000002800000c0000050000003000006c000013000006c0000160000024000014000004c0000160000030000012000006400000a000005000001b000001000001b0000044000011000006400001e0000058000003000003400001400000340000090000014000010000007800001b00000080000020000078000003
  | 7 => 0x80000000000014000000c00000e000005c00001a000005c00001b0000020000019000004c00000e0000068000005000006c0000000000018000007000007400000100000480000180000064000002000003c00001e000006c000004000004400001b000002800000e0000064000011000003800000a000004400000e000002c000018000002c00000d000004c00001b00000540000070000068000008000006c0000070000024000018000002000000800000580000150000028000018000001c0000140000024000006000001c000018000006800000b000002c00000400000200000000000044000017000002800000300000000000030000040000019000000800000b000005000000300000540000010000044000017000001000000a000007400001c00000140000190000064000008000001800001900000740000010000068000019000006800000f000001c000007000003c000017
  | 8 => 0x20000015000003c00001500000040000040000030000011000005c000005000005400001a00000780000150000010000006000004c00000e0000010000015000005000000c000006000001600000340000020000034000004000004c000007000006c000006000002c00001c000000c000019000002c000013000002400000b00000240000190000000000011000005000000c00000440000090000050000000000006c000014000002000001a000000c00000600000140000150000064000015000003800000a000004c00000500000340000160000044000009000000800001e0000054000012000003c0000020000030000012000006400001900000200000190000054000011000001c000008000006800001a000001800001b000000000000c000001800001400000200000060000038000015000002800001b00000680000150000004000008000000800000300000140000080000044000004
  | 9 => 0x5000001800000000000020000040000006000006400001b000002800001d0000004000005000004400001a000004800001000000300000050000040000005000005c0000040000060000012000001000000d000002000001c000006c00001500000100000030000078000005000002c000005000001c00000f000007800000b000006c000007000005c000012000006400000c000007000001e000004800001e000004800000e000004400001c000000400000c0000054000015000002000001600000440000020000068000015000005c00001700000540000180000074000018000001800001d000003000000300000540000030000000000011000005c000017000002000001300000640000110000060000008000003000001500000400000060000020000001000003000001e000002000001c0000008000007000000c000008000000c00001b0000014000012000003c000012000004800001d
  | 10 => 0x4000000000006400000c000001800001c000004c0000090000048000006000001c00000c000004c00000b000005c00001c0000070000005000004400001b000003800001b00000400000020000058000018000004c000007000006400000200000200000050000044000013000002c0000170000068000009000002800001700000600000030000004000006000000400001c000003000000b000000000000a000003c000009000006400000d00000080000190000024000002000005400001d000006c0000040000048000019000001800000200000380000190000038000009000000800001200000400000150000008000006000006800001c000001800001e0000074000017000004400001e0000058000017000002800000c000006c00001700000040000080000020000009000001c0000060000050000013000005800000a000002000000b000005800000b0000030000012000007000000e
  | 11 => 0x34000012000002000001a00000200000160000068000008000006000001d000005c000000000005c00000d00000480000120000060000011000001000000c000005c000000000007800000a000003800000d000003000000c000002c00001c0000064000016000004c000014000000c00001b00000700000180000030000011000001c000005000000800001b000007000000f0000064000012000006800001e0000038000009000002400000500000780000030000030000002000007000001c000005400001e0000018000011000000c00001a0000028000018000002c000018000003000001b0000004000015000002800001d0000074000001000004c00001100000400000080000028000008000003c000015000006c000012000004000001b000001000001d000002c000005000006800000b000000000000200000100000050000014000004000002400000a0000050000018000001c000006
  | 12 => 0x400001c000002400000e0000058000011000005c00000900000700000140000074000005000005000000d000007000000c0000048000001000001000001c00000240000150000068000012000005c00001a0000044000014000003c00001d000003000001a000006800001800000400000000000060000001000002c00000400000580000080000020000007000002800001b000000c000014000000000001c000005800000e00000580000020000008000019000002c00000e000005400000a00000200000130000028000017000002c00000d000004800001400000080000180000044000011000000c00001b000006800000f00000200000110000014000014000004c000005000004400001e00000400000180000074000008000007800000f0000054000017000004c0000070000050000002000004400001d000005400001b0000078000007000001800001d00000540000060000044000018
  | 13 => 0x3400000f000001800000f000005c00001a00000180000170000064000019000004400000a0000060000015000007800000f000002c000009000000800000b000006c00000e000003800001b000006c00000e000001000000a000001800000a0000050000013000005c000016000005000001c000001400001e000005400000c00000280000120000014000012000006000001200000180000110000054000001000001800000e000002c000012000006c00001d0000038000000000003000001d000004800001200000540000180000014000005000000c00001200000080000090000028000015000000c00001e000002800000d000002800000d000005800000c000001800000f000002c000009000007000001d000006c00001300000200000140000044000019000002400000d0000058000013000001800001a0000010000003000005800001c00000580000190000050000011000006800000d
  | 14 => 0xc00000c00000740000020000004000011000004c0000070000030000004000003c0000060000058000013000006c00000400000140000150000018000019000000400000200000200000030000028000003000001000000f000007400000c0000020000007000001400001c00000140000020000044000008000000000001d0000070000013000003c0000140000064000016000005800000a00000340000010000014000011000006400001800000640000040000004000000000005000001a000001000000c000002c0000100000008000011000005c000004000003400000b0000054000003000000c0000060000044000013000000000000900000400000090000074000006000001800001c000002c00000c000005800000f000000400000600000600000050000058000004000000c000017000006800000c0000000000014000005c0000030000028000006000006400001a000007400000e
  | 15 => 0x3400001c0000050000001000006000000d000002c00001e000003800001c00000100000020000060000004000006c0000180000050000014000005c000002000002400000b000006c0000180000034000006000004800001200000280000050000064000012000002c0000100000048000007000004c0000080000060000005000003c00001e000003800001e000002400000c000006400000a000006800001700000240000140000040000013000007800000100000040000180000078000018000002400000b000002400001e000003c00000500000180000090000040000014000001c00000f000003c00001a00000400000070000070000001000006000001d000004c000011000003c000017000006400001b0000078000002000002c00000f0000044000007000001800001d00000400000190000048000006000005c0000090000078000001000003c00001e0000030000007000000c000004
  | _ => 0

private def borderWordT0B7 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x44000015000004800001000000740000050000074000008000004000001800000280000080000038000007000002000000b00000440000070000034000014000003800000f00000700000140000064000018000004800000e000005400001c000004000000b0000034000005000004c000007000004c000016000002c000004000005c00001c0000010000000000004800000f00000480000090000044000001000005000000e000004c000014000000c00000a00000080000100000024000013000002000001a0000028000012000005800001700000000000010000064000019000007800001a000005c00000900000580000000000004000000000002c00001e000001800001d0000064000002000006800000a000001c000013000001800000b000002c000019000003800000c0000010000008000007000001600000680000020000000000003000000400000500000200000000000000000012
  | 1 => 0x4c0000170000034000003000003c00001200000580000160000068000016000006800001b000004000001b0000008000009000004c0000150000020000009000000c00000d0000068000004000006c00000f000000400000f0000034000010000002800000f000006000001200000780000030000070000006000005400000a00000380000010000024000007000007800001a00000340000070000018000004000006000001a000006800000a00000300000160000024000001000005c00000d000002c000000000006800001600000640000020000034000006000002400000a000000c000002000002800001100000140000010000048000003000000c000016000006000000a0000058000010000002400001e000001400000f000000800000f000006000000d000003c0000000000054000018000001800000f000000000001e000005c0000020000058000017000002400000a000006c000016
  | 2 => 0x200000020000068000002000006c000010000000800001c0000078000003000006c00001e000003400001a0000074000014000003800001200000540000180000018000007000004400000a0000034000006000002000000e000003400001b000007400001b0000048000007000005400001d00000280000010000064000015000001c000006000002c00000a000006c00000e000000c00001a000001400001d000002000000500000500000080000030000018000003c00000b000005800000400000480000080000018000001000001000000e00000000000170000020000016000007000001c00000000000120000024000014000006c000017000001c000011000001c000008000007800000d00000500000090000004000004000004c00001a000006400001c000000800000e0000040000006000000c000015000004c0000040000078000007000002400000a0000014000010000000c000014
  | 3 => 0x5800001e0000078000007000001c00001d000004c000007000001c00001d000005000001e0000004000007000004c00000600000400000060000010000012000001800000f000005c00001200000680000190000038000010000007000001c000002c000000000003800001d0000054000004000004000000e0000058000009000004000001e0000054000016000002400000c000000c00000b000007000000c00000300000090000000000002000003000001a0000054000006000007000000400000140000010000044000003000001c00001900000240000020000000000003000005c00000e0000078000014000004c00000f0000030000007000004c000003000003c00000d00000280000170000008000006000004800001a00000440000070000064000005000004000000c000006400000600000740000160000038000000000006400001a000007000001c00000740000090000008000016
  | 4 => 0x4400000f000000c0000190000038000003000007400001a000001000000c0000024000007000003800000a000004000001100000740000040000028000003000002000001a0000078000018000004c0000030000064000013000002800000e000001000001e000003000000e000001c00001800000340000130000048000011000006800000700000640000040000024000013000006c00000f000001800000c0000044000010000001c00000c0000018000010000000c0000190000078000017000004c00001e00000140000020000048000019000001000001b000002c00000d00000240000190000068000015000000c00000d0000068000016000002c00000f0000060000000000006000001d000000c0000090000050000001000003000000e000000c0000050000060000001000004000000c000000400000c000005400000600000200000030000000000005000000400001d0000064000014
  | 5 => 0x40000060000000000006000001d0000010000011000001400001b0000054000017000003c00001a000000c00000a0000058000005000005000001d000007000001e00000240000180000038000001000001000000f000001800000d000003800000000000140000130000034000012000001800001e000001400000b000001000001b000000800001d0000078000012000001c000016000006800000d000000400001200000040000030000004000001000006000000a000007800000f000006800001500000380000190000004000009000001000001b000003400000e000005c000019000001c000011000001c00000f0000000000011000006800000000000080000180000034000017000003c00001d00000580000180000064000016000001400001d000002400001e000001c0000080000044000013000007400001d000003000000400000580000130000034000017000005c00001d
  | 6 => 0x74000000000002000000f000004400000d000003400001500000440000140000020000003000004000000b000006800000f000005800000100000040000170000020000019000004c00001c00000580000110000038000007000003000000a000004400000f00000080000090000034000000000001c000000000002000000d00000580000090000048000010000000000001500000140000170000064000019000000c000016000005c00001900000740000030000044000000000007400000200000540000040000034000016000002800000b000001000000b000003c000015000007000000d00000340000060000034000000000003400000b000000000001c000001400001b000003800001c0000028000000000000c0000050000048000009000004400000800000000000070000044000011000004c00000b000005c00001c000006000001a0000048000005000004800000e0000050000016
  | 7 => 0x7400000000000380000060000018000008000004c00000b00000780000110000058000008000004800001e0000030000018000001800000e00000100000050000054000017000006400000b0000050000017000000c000003000003800000c0000068000017000007000000f000007400000d000005000000100000380000170000018000003000004c00001200000000000090000020000006000004c000016000001400001d000004c0000010000048000008000006c0000060000018000004000005c000001000003c000011000004400001e0000024000003000000c0000130000034000002000007800001d0000038000019000001400001e000001800000c00000540000130000048000018000006c00001d0000060000011000002c000003000002800000f0000008000000000007000000c0000028000011000007000001d0000068000008000004400000a000002c0000090000078000018
  | 8 => 0x0
  | 9 => 0x0
  | _ => 0

def borderWord (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => borderWordT0B0 i
  | 1 => borderWordT0B1 i
  | 2 => borderWordT0B2 i
  | 3 => borderWordT0B3 i
  | 4 => borderWordT0B4 i
  | 5 => borderWordT0B5 i
  | 6 => borderWordT0B6 i
  | 7 => borderWordT0B7 i
  | _ => 0

private def quotientT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1ab400053400028040008c400019ec00089f00018a800063b00026240008f30001f440005fb0002d540008e400015c800052f000159c0006c70001b840006e200026b80008bb000228c00066e00020a00009080002248000a700001a400006f700020380007160001ff400070000016880009e2000256c00096d0001ba400077000019380008290001b500006d20001e1400086e0001eb80004b20002d500007f70001f540007680001d380008ef00021dc000aed0001dd400064300017ac0008140001df40007540001e74000783000222c0006c0000240400063f000190000084d0001cfc000a560001a6800080200023e400092b00014c80007410002094000a3a00021480007ef0002a3c0007440001c900008220002720000a140001afc0007d300014a400096e00017f40007e300024480007420001a2c00061700017680008940001e540007e50001a640005dd00021840008df00019ac000b0f
  | 1 => 0x2408000707000352c000a7f0002444000af60002d0c0008310003088000db200030780009cc0003c00000b800002b6800094200022f800095e0002f380008ac00027dc000da30002c840009df000344c000c450002800000e270001d2c000b5000024b4000a650002d8000083f00021e8000d8a000347c000c8e0002aac000a430002a78000b950002f2c000ae10002b5c000c6a00026e00008f000035f0000ab20002cd4000aff0002334000bd10003014000ca200028180008b40002c1400081d00021c0000b2600027f000090b00029ac0008b10003a8c0009910002848000bd100025cc000ea10002728000b9f0002f94000e460001b28000a8e00035a0000e75000237c000c050003a10000ad20002a5c0009da0002d94000deb0002c680009540001f18000ed60002c84000c4900031d40009aa00023e0000ad900023d80007f20002ccc000cb800022780009230003018000b530001e64000f1d
  | 2 => 0x1cc000069e00034c400099100021d00009b30002cc0000aad0002cfc000b3b00027900008ac0002ce4000b1000028980007ee000235c000a1000020c400090f00021400008760002368000749000244c0008790002448000cc900023dc000a240001bec00079d00022f00009570001ef4000b880002b48000ae3000285c00093d000257800096800024640008b30002ad0000b7900021840008c0000288800097500026f800085e0001bf0000aa100021ac000be600026bc0008970002a6c00090500025200006bd00022b00006a90001f500007e30002d5000079e00022e80009580001f5c000ba00001cb400094400028c8000c270001e18000a7e0002590000cab00026600007c50002f8000091300026e40008d900029a0000bbc00023d80008950002078000b7800022880009ec00025bc0008d200021e400092200028300007f50002860000a6900022280007b300020440008ad0002118000b91
  | 3 => 0x1b0800059d000319c00095a0001ff0000af900028dc000a7a00031a8000bbc0002b900008cc000284c000ab10002ba40008ab00021ec00072f0001c240008a00002414000b4500023e400087200029500008ec00024cc000b0400023e00009030001fc000081a0001fd00007960001d24000d220002dd0000985000235c0008c800022f4000acf00028e00008c30002760000c51000256800096a0001fbc00096f00025e000069f000230c00098a0001c24000acc00023940005b600029b0000b2d00025dc0008f60002aa00008be000238c00087b0002bdc0009470002548000aa900025dc000c7800020940008870002948000cc800022e0000aa60002360000af200026b400095900030e80008ad00025f40008d0000241c000bc400025040009e400019bc000acf000236c000b3a000217400079b000210400094c000213000077d00027a40009fb000296000089b00021d0000a0800023bc000c1b
  | 4 => 0x17b00004c900024340005ce0001e1400070d0001eec00096e0002d6c000a1100023f4000822000277c0007ba0002ad00007070001ff400087c0001644000b190001e600009b50001fe000084800020500007a000024a40009900001f3c00086000026180008e70001d1c0007950001b28000ac500025e000087000020d00008a90002c7400083e0001d8800092100023340009650001c240008ef000292400088b0001994000899000286c0007d60001e680009630001b9c00080e00023ac00082600022800006ff00023a800066800017840008a100022b00007ec0001cb80009d100025a00009c8000202c00086300021d4000a290001a6800085e0001e54000bb3000279400094c00029e80008700002398000776000236c00092b000231800083200022440009e300013a00008fe00024940008ae0001e9000097b0001d9800086400023f40006f40001ee400053200020d40007e800022ac000a0d
  | 5 => 0x123800031900018300004eb000146c00048d00016c40004bd0001c7800062a00017780006670001bc400051c000168c0004fc00010700005bb00019f400057a0000fa800079f00011680004eb00013a00005eb00016840007aa0000b3400052b00017340005e900016800004c100010140008f30001af40006a70001af00004c60001bf80005e8000146400057900016f8000633000107000049f0001a4c0006bc00015c000054e00011340004ca000126c00078600018540004390001aac00039c0000f3000059100013ac00049600017e00003f4000183800054d00013840005ed00015300006af000140c00048300016f40007e600011e8000657000165800075200014100006780001fac0004f30001a8000049900017700005b50001e900004ef000128c0007fa0001104000688000174800058e000110400061a00010d40003b6000194c0005cc0000c08000471000153400059300011e80007c4
  | 6 => 0x16d400075d000260400064800022480007a00001e000008d1000210000078000018d800069e00023300008ea00024c00005d500021080005630001d8c0005b20002620000794000251c00091f00022680006c000027580007220001c700008720001c0c00083a00019a40005b3000266c0008e9000285c0008b90001e3800069500016ac000721000185800083b000162400096b00021bc0008830002bbc0006ce0001d9c000a140001c0c00054900019b400062b00020e40009190002290000864000148400071300023c000072d00023e00007fb00020100007800001a0800077300014fc0007d800016dc0008bd000291c0006da000200c0009260001d3000078d00027e00006760001f6c0008a400026d40006c80002694000985000136400097100015640007fe00020180007830001d800004dd000227800060a00016dc00086a0001aac0005dc0001dd40009050002804000a2200017b0000790
  | 7 => 0x1c00000bef000334800076b0002f140008320002ecc000c0100025e0000b140002588000a190002cec000b4e0003464000a4100029a80007880002b740008760002894000bcb0002b50000ad00002538000bfa0002b98000a3c0002510000c800001cd0000b7e0002b9c00066900031fc000cb100038b0000bbb0003594000a8c0002ae00009ce0002934000aad00020c4000ca6000287c000b7300037000009c6000293c000bfc00025a000087100027f400066f0002bd0000b3c0002c90000a9e000204c000c9700031d800076400025d00009c30002ab40009840002b740009580001e8c000b8900024e0000c5d00036bc000b4b0002a00000d320002f74000ae90002a5c00093900031dc000a600002988000a8d0003108000b7c0001b44000bed000215c000b4900027bc000bac0002e8400056b0003090000c0700022c00009a800020a000099d0002a3c000b700002efc000b7c0001d200009ff
  | 8 => 0x1ca80009320002f940007af0001e6400097e0002c4c000aa300023e0000b7e0002154000a6400020b00009a40002e000007f400034200008bf000209000070a00027980007fe0002620000a8600021d400089e0002a98000ace0002a14000b020001cf400072b0001fc8000885000321c0008520002ec00009fa0002d9c00061100029100008f00001e980008930001eec000baf00027e400088b0002d3800087f0002ac8000a2c000226400065800024e00006d60002c180009e20002bd00008860001d340007cf0002bdc00065b00027f4000aa600023540007d10001d500007010001ea40009bf0002204000bd1000291c000a79000256c00086f000279c000b6a000283c00063700027e4000a55000292c00082e0003180000b8d00018e8000a2e00022e4000840000266c000aba0002cc40005f700025ec0009fc0002aa40006fe00026e4000a770002c78000c0000027f00008540001e2c000a80
  | 9 => 0x1be40008e10002c940008110002668000b0e0002dec000b6e0002e64000c180002610000a4e00025100009bb0002d680008610002d2c000785000217000075c00032900009f00002c7c0009490002bec0007e600024b400093b000267c000a66000228000094c000204c0006b40002e78000b520002e9c0009d70002a54000748000228000085700025dc00091b0001cac000baf000295800093600030600008da0002970000a3f00021c00005b80001f040005970002a100008a00002e24000a8f0001d08000a4e00025a000082a00027a0000a7700022ec0008330001dd800078f0001f740009fd0002510000b040002978000b4b0002e0c0008d10002bec00094000027a800076900026e80009160002ae40009220002bc8000ab40001b18000acb000207c0009490001db00009c70002a800005350001e0c00090500022f000074f00024b00009490002da8000b9f00027ac0009f8000212400089f
  | 10 => 0x185c00092c0002750000667000286c00082100026c80009c40002b7c000c06000212c0009ca00025cc000a520002e8c0007e80002c040007b70001ff80008b10002d88000b680002d5c0009650002940000b330002b5000084500026dc0009e80002b180009d3000273c00075300030f0000afd0002e180007aa000322c00088000028ac00097100026340009a00001eb0000b53000275c0008f400034b40008c70002458000b10000248c00068c000256400054b0002d88000a2f0002b78000a9e0001c34000a9300023d00007f100024d40009ce0001cc00007610001a500009120001b700007f400024b4000c5900027b40009af00027fc0009bd00029580009bf0002de00008ef0002a58000b1800028c80007a90002f3c0009e20001e98000912000249000085e00019a8000a3800030800006ed00025c0000b3d00029c00008c400025dc0007260002b94000af50002790000a150001e60000872
  | 11 => 0xef000064300019f80004b80001ce00004f20001d000005c00001afc000654000173000088500019000006860001a7c00062200016b4000538000173c0005840001744000806000158c0005d100012740007330001ef800058700015a800065b00019840005130001a240004fd0001d400007c10001f2000073200021dc0004c30001e5000059c000154800051b000121000070000013f40006f800022bc00059000019e8000816000178c00037500015d00003120001b6400059200020240004ae0000ebc00076b000182c0005560001a1c0004f4000108400061c00013a80004df0000f400005b6000175c00069d0001e5000071c0001fbc00076700018d000060b0001d0800050d0001c540006860001c5800043c0001c2c0005bb00013ac000618000157c0004f7000130c00068b0001c9800028400018cc0007f000012ac00044e00010f000050100018d00007640001aac0006b500014e4000524
  | 12 => 0x25fc00090b0002d94000c6800029f8000ac700027bc00086c00039200007ed00020e8000ad200033a4000a1900025ec0008850002b600006d600026c0000a100002f340008a50002bb40008aa0002de4000ac40002d18000a1700027cc000a740002ad4000adc0002c24000c1000026a0000bce0003074000af80002cbc000c280002a3c00097700023c40008500002360000b3c00022640006b90003008000a360002eb40009a90001d20000ceb0002fb0000a8700027b000089d0002074000d80000289c000a3b0002310000c3b00031b40008d0000200000073100020f8000b84000297c000c1c0002374000b170002cdc0008e00002c08000a6a0001a50000a81000299c0008e80002fc00009e50003750000a9a0002f0400084d0001914000c9a00020dc000cfb0001e180009d40001ea0000b380002ac800087e0002d78000b5800026f00008d900024b00008140002da8000b850002044000c20
  | 13 => 0x2aa8000cf00003d34000b550003948000eaa00039c4000c8b00046b0000e780003760000edd0003efc000b9c0003b40000e9a0003fe000082300039e4000d6d0003628000ab30003668000da300045c4000c100002880000c5600031d8000f900003148000ebd00041c8000ef30003874000e400003f68000f7e000434c00102d0003d80000c830003ff8000c190003494000fd10002b74000cb80003164000c940003e60000e630002a900011dd0004070000d0b0003240000c6600032dc000e81000323c000b4100030ac000ee400035c8000a670003204000bcf00032f8000ec6000310c00106500029080011550003c64000e6e0003544000ee50003208000e970002b68000bec0003fe0000caf000450c000d8300034ec000d430002f30000d5d0002bdc0012460003364000d180002d80000ee10003734000d4e0003dfc000c9600034f4000dde0003a78000c9a00042b0000f3800028c80012cb
  | 14 => 0x1fa4000b440003250000c5a00026d8000c5000026e000073c00027840009b6000240400096f00031180008fa0002da40007730002f7400062b0001b9400095700031ec000b030002fd400099e0002940000a24000264c000a3800025100008b500028840008ff00021d0000b30000258c000b11000343c000ccc0002200000be40002164000975000290c0007ca00025e00009ed00026680007320002b140008cb00036dc0009b70001e28000b4f0002c24000bd700024c0000b1900025ac000d4a00028d80007b100021c4000b5b00021c0000a6b000232c0009410001ed4000bb30002544000b0000021dc000b3f0002fd800094800021f4000b4f0001df8000b210002a600008d90002508000a37000250800071e0003258000a530001de0000c8500026f4000b1c00020a40007e6000264000095100024380008370002cac000a1400026440008fd0001ce80006920002814000bfe0002240000c43
  | 15 => 0x2648000ea80003ef0000ce800033940011180003144000ac60002910000fb10003488000cff000367000095300041b4000c74000377000063100029d4000ad30003b60000c9500035e8000bb4000371c000da90002730000d530003428000ce0000337c000c490002e80000b730003a10000cb90003ec4000f7a00030c0000e810002f08000d980003998000d3000040e8000d0f0003048000a7d0002e98000abc00043ac000cf90002b54000e5f0003b7c000d69000360c000ce7000308c000d9f0002b140009f3000297c000e4900021c8000b4c0002e44000c1200036c00010ef000304c000f1f0002ecc000f6e0003738000e730002aa0000ee90003218000e980002a50000c690002e48000b9600030bc000af400038d0000ec80002e0c000f250003338000d100003098000c310003694000bee0003220000cef00036ec00091b000372c000c8f0002ae4000b1f0003bd8000e570002980001162
  | _ => 0

private def quotientT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1d400006750001f480007af00023800008f40001c6400066c000225c0005c800016b400068a00028200005c40001c200005740001c4c00044d000194c0006b500023cc00063f00025cc000840000261c00071d000280c0008770001d2c00085f00020b400081b0001ee80006830001af800071d000219000086e00017400006ec0001ba80007c900016480006ad0001a540008a700020140004aa00029b000081a00021140007c600017880007450001a3800088100019dc0006f50001d6000088a00019e0000658000180400081c00023700006e500017300006620001a8800085300019040007780001b6c00070000021c00005bd0001acc00075900019b8000871000273c0007f00001cd40007fc000284c00067f0001e340006d30001840000869000186c00083c0001dcc0005e50001b000006fa0001ff80005bd0001b740007fb0001ce800058100016300007200002324000a3700018a40008c3
  | 1 => 0x21400008e400029940005c000027bc000b5c0002a1800089b0002920000a6b00027900009c300030000007d1000285c00081600028a800062b00027f80008af00024500009970002e2000095700031280009a20001f80000a320001e4c000bd40001e7c0009ba00034240007540002480000a040002b2c000ac00002dcc000aad00027c80009f100029c00009470002998000b1000021d000069f0002e100009bc0002a54000b390001e0c000a590002b0800091f00026540008b90002d480009dd00023800007e900021940006c50001e5c0006c900026c000091e000260c0009310001d280009cf00022300009ec0002b34000a820002268000a4f0002c70000ad5000255c000aef00026380008db00026a00009bb0001cf8000af400025740009b500023a0000c88000296400099a0002bd80008010002614000a4d00023c40008d5000263c000a9000026c00009730002e84000c4c0001f84000b95
  | 2 => 0x2bd800080c0002e84000c6c0001b500009550001984000ab800036ac000d2700025b80008340003354000e130000fd800086900015540007bf000271800099400029f000091c0002dc00006ad000232c000afb000316c000cc100024e800073800028080009410002ef4000aaa000110c000ba2000238c00093200023280007110001aa0000a900001d10000b920002c3800098300024d80007880003704000b9e000277c0008920002980000acd0002730000b8c00020d400082100021440008ab0001e4c000b010002368000c54000371800091a0002e340009000002544000a4100029fc000a540002814000a1f000316c000bb100025e00008110002a0c000cfd0002c10000b4d00036e8000ba70001e84000b2f0002d30000b0e00027ec0009d00001cdc000a5100016d4000a370002f280009f00001ffc0008d80001460000c5e00027f4000b3f0001ed40007b30003198000a040003074000e3f
  | 3 => 0x3870000aa80003d8c000f3d0002d58000a1d0003414000db1000414800119c00036d8000c7b0003e0c0011e50002f98000cd00002360000afc0003e04000be70002884000fd2000337c000a5e00038cc000fdb00035fc0010c00002764000c5f0002900000d550003a3c000b500001a880010610003328000b98000307c000b7c0003168000fbf000301400106e0003e74000cc70002c54000cc60003df4000e2f0003aa0000bbe0002f50000d5c00039d4000c630002b680009f80003970000777000256c0011c90002c48000daa000410c000afa0004664000dd30003b14000ee3000339c000fd100038fc000d600003bfc0010420002a40000aa2000461c0011c50002698000ea40004cfc000fca0002d40000e0c00036b8000e0c0003550000da00002e60000f5d00031e4000f6f0003d68000d940002e5c000efa000235c000b830003cd40011e600025ec000a590004060000ae400035a00010e5
  | 4 => 0x2c1c0009cd0004300000e080002a40000a5f00039340011b900042540010e7000335c000c9100033940010940002d08000bba00029a8000d930002c9c000cf2000247400093800031180009230002748000a6400039340011e0000322c000bc400021b4000abe0003434000dd40001dc4000e720002f38000bea000365c000ad60003168000c7d0002850000ebc00040d4000d1c0002e00000dad00035d8000eaf000354c0009f5000256c000d5600028f8000d550002e48000c5000037d8000a000002fd0000b180002d40000b0d0003370000c460003b14000b4a000361c000ce80003248000d290002cf4000b3e0003a8c00100900033e8000c7600034a800118600036cc000c900003db4000e610002c90000d6b00035d8000e490003140000c52000328c000ea60002a10000dc50003318000c4600030c4000d1d0002ca8000c5700032b0000f200003004000a6b0003130000a050003b58000f26
  | 5 => 0x29a000089300043e4000da40002e2c000d29000374c00113f00046c40011310003644000c4d00030340010fc00039e8000ce80002938000a2c00028b0000c370002dd4000e0d0003558000bb80003384000ae40003a64000f820003388000a4d0002860000b170002e50000aec00020dc0011dc0003890000ac60003280000bd60002ec4000ef8000319c000de40003a38000ef30003494000ff100029e8000e4200037880007d50002f44000c6000022a4000ca20002b600008a000039c0000eb7000381c000dd50003c44000dc000038cc000d120003be8000e950003778000ecf000394c000f180003258000a790003d680011670003cf4000deb00035ec000f7f0003830000e250004118000e2c000314c000ced00030c8000e3f00033bc000f070002a08000e240002bf400106c0002efc000ac400031b0000cfa00028dc000c6e00034a4000ec90003cbc000c210003294000c3f0003e20000e9a
  | 6 => 0x237000065b00031c40008b000027dc00085b00029a4000d720003a54000d0700029b8000a350002d8c000b5800036180009b700027240009b70001d0c000e20000216c000be30002768000ad8000288c0009a30002f70000bc00002b0000094d0002cf4000b150002454000aea0001efc000d670002c14000930000295c000adc0003708000a99000241c000c8c0002e0c000b7b0002584000cee0002ffc000b6f00024e40009c800031280009c4000261c000aad00021b00009990002fbc000a670002d9400097b0002e0c0009ba00022d8000b0e0002ae4000a7200029b4000cb30003154000b060002c08000a2e0002e48000bac0002828000b05000255c000f0b0003124000bfe00034c4000c850002db40009980002bb0000aa90002d4c000b480002eb8000bc400018f4000b4b0002d50000b6200028a4000c5000026e4000b6b0002e38000a0a00029e40006b9000293800093c00033a8000c19
  | 7 => 0x1bb40004640001d7c00079a0001d380004130001cac00071100022ec00067d00019bc0007a10001d700007870001fd000058300010840006ca00022280006e20000dac00094d00011fc000621000181400078a0001a380008d20000d5800054e000197c0006a900019cc0006530000f34000b540001da00007190001e7c00061f00021b80007b300014f400070c0001f5c00066400014cc00063c0001d100008880001f8400061500013640004d200017600008830001db800048b00023500003af00013e80007a000016b800067f00022fc00045f0001c300007a60001d1800069700018900006e200018e400042b0001ca400086200018d000078f0001a8400090e00012f40006dd000297c0006fc00022c40005c10001ce0000550000224c0006d30001bdc0008ef00017600007420001ac4000841000165800076f00011ec00054d000219c0007aa0000dcc00045d00019e8000536000184c000846
  | 8 => 0x25e8000a270002ed8000a1c00016f000097e0001904000b570002f94000ad40001d0c00079200027d0000c9e00023740008690002bd00006580002fe800081500028e40007b00002b80000ad700020ec0008170002af800094c0001fc00009890002324000a8200024bc0008230002a4c000a6700026cc00089d00026ec00063400017dc00097c0002014000b530001e780009050002484000b2a000298c000a6e0002380000ac200025500005d80001d480007390002794000b780002654000a36000124c00097e0002764000a16000384c000ae400029d800094700029bc0008bc000200c0008dd0002198000abe0002f340009fe00027d400091c00023ec0009e80002e900008e10002a38000ae800026800009ba00031580009cf0002390000a730001c480009ab00022800009e300029f0000743000262c0008030001460000a6e00024800008850001e44000a7c000343c0009df000267000099a
  | 9 => 0x2d7c000f210003c58000be300024b0000a7c0002dc4000f3a0003464000e3a0002c2c000c4c0003074000f560003cb8000ccf000350c00092300040ec000b6f0002b98000ce90002f74000c9a0002434000dfc00030c8000d100002924000d39000236c000ee9000359c000877000381c000e6800037f4000b880003dd4000c130003050000cf700030a0000ed20002d50000c460002c90000e9d0003560000ddc0003300000d020002e800008c10002e080006c40003118000d1f000311c000ad000020c000113a0003730000add0003a58000cff0003464000b6a00041f4000c3f0002bf0000e6f0002dbc000f1b0003b88000e400003104000cc30003c70000ddb0002d68000ba30004080000d620002c08000ecf000404c000ba600027a4000e360002ca4000cb60002f2c000e880003cfc0007f90003950000f3800022d0000b2d0002ea4000cb20002d84000d280003fc8000a560002730000b7f
  | 10 => 0x2748000c210003b1c000c330001900000c2100032380010d3000366800102e00028dc000d910002824000d2600036a0000aa300043cc000af50002f5c000a2700030d400085600030c0000d230002918000a0b00033f8000f23000341c000caa0002510000b1f0002f34000c280003d10000a850002ddc0009db0003a84000789000317c000af50002690000dd70002cb8000c9200030ac000bd30003260000c8200036f4000c240002a480007750002d940008a500037b0000e0e00031940009970001f28000c22000332800093e00037c4001060000326800098500033880009880002e4c000bae0002a10000f6d0003458000d47000339800094b00031cc000fa0000351000097500032b4000e560002f78000c840003f78000e120002564000c8900036bc000c300003070000e510003da400084a0003670000e3d0002f9c000952000317c000cec0003a1c000ed60003a2c000a860002854000e24
  | 11 => 0x29d0000c6600036d0000d4b00023c8000e93000375400110c000432c0010ba0003200000d680002ee0000e0e0003f68000b520003c3c0009cb0002ec80009760004210000a950003c14000ccf00036cc00095b0002f8c000d1300033dc000c15000308c000d9a0002e840009a50003cf4000e93000363c000a350003808000a7c0002a3c000ba90003010000d9a0002c94000e7b00034e0000d6e0003768000c660003998000bfd0002b880006fb0002ae40007270003734000c42000395c000cfd00024ec000fd000030f8000b75000387c00108f0003414000b190002f40000a830002d00000ca70002d10000f4c00036d8000ead0003d440009bb0003be4000d0900032d00009b00003438000c3600034e8000d0f0003d00000d7e00026d4000e1b000317c000d84000258c000e340003cbc0007ba0002a00000cc80002d34000a170003234000c2a0003dc4000e910003918000c260002c6c000bf4
  | 12 => 0x2850000b6700032d4000acf0001f84000b5200029ac000c110003c10000ece0002754000b320002fb4000d10000391800097500037140009000002a14000abe0003648000c130003564000c440002e98000d010002ab0000b8c0002f3c000a2d0003720000cdd0003364000a4a0003bac000c39000328c0007c700039a4000b090002810000bc70002fec000cbe0002a68000b840002cf0000b5400038c4000bef000325c000c940002ad400069d00030940006e1000349c000cb90002fcc000bb10002210000cd30002910000b450003240000d8a00026b000087000027bc000adc00025c00009ef0002e14000f1d0002c80000c380002b8c000a34000325c000d56000341c000a8b0003538000d110003094000b610003e70000b0200028d40009fe000302c000b720001e60000bb70003dc000096400028a4000d4400031c0000971000320400099600037b8000c8900032140009b30002884000a96
  | 13 => 0x1a2400080200021fc000878000179c00070b0001e30000758000250c00067c0001ca00009da0001e500007ed00023a800060600019e400066100021500007720001900000921000169c00073c00016700008cb0001e6c0007a600018b400060d0001f48000654000209c000703000239400092e0001f1c00072900025b800070300020040006950001c0800065c0001dfc000644000182800084a000220400080000025d4000932000186c0002fc0001e9400049e0001da00006b2000222c0003ef000129c0009560001bd4000776000227c0006d300015800006d500023580005960001490000701000174800072a00020800007e200022840007540001d780008240001e7400059600022e400083400022640006cf00027d80005e400019a00006a40001f680006830001a0800068f000242c0004a00001b9c00092a00012e400049200013f000062d00020e40007e6000233c00065e0001598000634
  | 14 => 0x34b0000ce400032d40010cd0002a9c000aed0002594000d880004c18000b280002638000ca90003c60000fca00024ec000b0600031a00008160003474000eb100032b00009770003748000a6f00033c0000d200003bdc000ccf0002e14000b5600034d4000ca90003a5c000f160002700000e0f000362c000b1500035cc000ba0000316c000caa00024d4000b910003550000b0d00025280009340003bd0000e1d0003644000c8000025e4000e1c00039c400099800029a8000c130002d540010060002b00000c9000025640010f70004834000b8e0002b5c000b6000028ac000d5900038b4000ca50003180000bd5000384c000b4e0003a30000ada0002450000cda0003020000c38000392c000cb20003f58000f4e00038b80007650002220000ef00003114000ede0001e0c000d320002bc4000f4300031dc000baa00030cc0010ad0002ec8000cc50002ac40009d00004114000af200036f4000da2
  | 15 => 0x3eac0011ee0003ef000100d000434c000d6a0003b440013c90005a940012db0003bec0010ac000439000133500043940011eb00045b00009bc00049b40012df00039f4000c220003ec800102e0004e38000f6e0003474000f19000394000114b000376c0010ca0004fd800118000037140010840004338000fb90004c0000104300049540010e200042400010420004d80000eb20002c9c0010ca0003b780010e4000499400117400038280012fb0004ce0000b4f0003300000fa70004354000fc400037a4000f2a00034c00014b30005214000d0d0003e50001263000410400115c0003e9c00122000037b400121500048100010540004048000e0f00046200011b500028e4000e9000051a40010350004e300013370004034000b4e00034780011af00042ec0012b700039240011b00003af40014c20003f3400113e0003fc8001253000431400141600042e8000e120005be0000d040004214001401
  | _ => 0

private def quotientT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x34040011ec000388c0011340002a60000dd400026bc000b560003e94000f030002ec8000cbf0003cb4000ec50002c80000c88000389c00076b0002800000e21000389c000d2800041b4000c7e0003048000c430003854000cf80002ce0000a2e00036dc000e5d00039dc0011470002194000eff0003880000d6f0002dcc000b64000277c000de40002eb4000e06000363c000a040002b0c000a870003418000fac000424c000d8500031b8000e6e0003624000d5700025d00010070003480000fb40002ef4000c6f00029540011990003b580010310002df0000d8700029b8000ec80003c84000b3e00030fc000d6b00042d8000e3e0003ad8000c1c0002d94000f760003f04000ef00003350000f310002a8c000afd0003d74000b1b0003468000fad0003620000e90000255c000ce3000376c000cf00002e70000d6f0002a9c000f070002e1c000d0d00021e40009e800041c8000f3d000412c001064
  | 1 => 0x3e7c00158a00044c400110d0003fd800128700036500010b90003a100015f60003c100010710003cc0000fc90004c540011b50003dec0007730003c90000e8200045a8000efd00049dc000ee80003be80011110003a7800119b0003cf8000eea0003d880012f00004a0c000e8300039a0001077000428c000fbf0003f18000ff60003c8c0012da0003fcc0014a700059a0000cd400038a0000f4800039c40012dc000517800108f0003ffc0011d20004b18000d960003ad00011f50003e50000e85000353c001051000331800148b0003d7c00116e0003864001275000492400160300049b800113400041580011410004a740013a700045cc000f870004f5400134f00037000013340003f2c0010c30003514000ff4000476c000f9600040e800141000047d4000fab00039480012fe0004dc000104a000422800125100032e4000d0100042840012a600032a8000f6c0005bb00010db0004aac001502
  | 2 => 0x2e2c000a4e0002748000be30002284000a280001b080008da00032940008490001b140007ae0002ef40009b10001ae400085800022540004b100024a4000aa600025cc0007b80002eb4000a9a000299800095c0002f08000a7d000242800097a0002b9c000ab00002a8c0009ad0001a600008f700023d40008da0001ca40007440001cc8000aef0001bf40008ea00026c400086c00020d40007110002da0000be40002b9c0008f900021f00008330001f840009be0001ce000097500023ac000a320001c6800097800018ac000c25000379000093a0001e8000095a00026bc000a2200023d40007fb00029180007d400026e80008000002238000768000224c000af90002cc0000ab000027fc000a910002ac8000968000287400065500028180009fd000228000092b0001fb000084800025a8000a1600023940007e30001b18000af700027880008a300018540008f500031840009d20002d24000ad6
  | 3 => 0x32b8000c9f000314c000aaf000282c000b2f0002dcc000bdf0003870000c830002a0c000a8c0002e5c000d360002eac0009f30002bf40006e800034f0000c6200024dc000c0f0003020000b230003374000c42000212c000b3c0002290000bb10002524000cbd0003cb800099b0001f7c000d0c00026300009940003000000ccb0002788000e470002b28000ba8000380c00088b00020840009060002c3c000c29000398c000c0a000267c000a1e00035e400091c000265c0009a600032a00009470002b6c000de80001fd8000a2e000349c00092700027e0000d6e0003778000b470002708000bc00002d700009f70002d24000ab900026240008980003b80000d6700020dc000bee0003540000b9700025d8000d2b0002a900009d00002da4000dfc00033d4000bf60002bc0000b740003538000bc30002c94000cc800022b0000b8c00033d0000f620002a1c0009850003fc80009860003414000b12
  | 4 => 0x22600005b00001f28000a180001cc4000a2b000143c0008240002408000b9a0001d0000058a0002390000cfd00015100005c70000c080007c20001d6c00059800021140007e80001b880006be0001c8800075a00021d000089900022500006a00001f0000065d0002288000a000000c240009df0002038000a530001fbc0005c5000180c0007020001b700006eb0001c0000069f00022040008b40002cc000096f00020340007270002a080009b4000150c0009070001f440005f40001d1800087000018c80007220002010000b270002ba000054d0002b040006b70001d5c0008670001fd80007290001a0400082000026500007620001a8c00089e0001bd800082800021b000091c0002a040008f8000129000077500024d40009bd00021880007f700013080009a700015780006aa000209c0005fc000143c0005d5000159800097f0001f34000a2800011600007090001fc80009ec0001cdc00098c
  | 5 => 0x288800086e0002cec000a4900023bc000bbb0001f70000bef00029b0000ee400026f000080e000248c000daa000279400098b000129800099a0002cc0000700000214c000b1f0001d50000a210002500000a630002430000c900002ae800088200026bc000a880002cac0008cc00019e8000ca000026c8000cfa00028a80009c90002af0000c05000264c000b730002c0c00090d0002c98000ad60003138000c92000281c0008300003530000cdf0002188000964000240400068700029780007d70002140000b500002810000b7d00032f80005ad00038cc000a6a0002e84000d650002c88000b200002b4800098500026c8000ae700024e8000b580002c74000ab90001e60000a9c00033ac0009440001914000a2e0002748000c1e0002be8000ac40001aa8000bbb0002c340008af0002aa000075b000256800097f000213400076e0003380000e2a000176000092300027b000098b0001f94000bdb
  | 6 => 0x26ec000780000366c000c94000285c000c630002a5000103c0003a44000ea700030b8000b2b0002b28000f4e0002ef80009400001fb4000da000029bc000b9600021d400086d0002278000a4200024800008420002ea4000fc500033e0000b6400023f00009d90002e78000d6f0001ca4000e220002c8c000ce600031640009cf0003238000a8600025dc000ce800035d4000a5700031a4000d940003528000e6f0002f900008440002dec000c090001c10000ba40002b70000a000002f10000a8c0002e1c0009050002d24000af60002ff80009730003938000a2600037dc000d8d0002ff8000b8d00029080007b30002ce4000d7e0002e04000ce30002a74000d0900030d4000afc0003774000bca0002820000c050002ae0000cd500028c4000bbc0002db4000d840002cc0000a2c000263000097b00028d4000a97000264400098c0002cc8000dcd00024ac000962000233c000c170002d38000dc4
  | 7 => 0x24b400071800032fc000c010002c04000c5500024cc000e840003a70000e230002dcc000b2300026a0000f1500034f40009c50001d90000adb00025800008da000236c000b64000246c000a1c00027c00008380002d4c000d880002bb80008ce00026c000099d000295c00094d0001dec000f7c0002c1c000bfe0003204000aa80002808000bdb00027fc000c080003494000b250002fa0000db70002578000b9f0002c5400060e0002a3c000a1a0001760000b69000271800079c0003054000bdf0002b30000bbd000339c000b280002e980009f30003a34000ba300031b0000c4b0002c64000c92000267c00073300030dc000e57000313c000d330002ad0000b170002f400009de0003748000a530002ab4000a4e0002298000b0400027d4000c60000263c000c390002ad0000c980001fcc0007dd00027580009a20002164000a1f0003078000cb90002c900009b50002208000b6f0002a7c000a81
  | 8 => 0x19d000055d0002a480005740001bf80008340001e98000992000262400081f0001c9c0007d10001f040009b000029ec00061a00015f00008a200018a400089d000119800064b00015940007d6000167c0005b90001df000092200023a40006f20001fc800073200016c000094b00016800009c2000234800074c0001eb40008dc000264c000716000196c00093200023840007ce0001fac0009530001f880008b70001e7c0004e100024380006ce00016d40007cb00017880005fd00022d800089e0001d440006c90001f5800073d0001aa80006de000264400071e000204400096e00023e80006f40001c4c00069b0001e70000a020001f840009970001a1c0007b100021d00007490002794000899000212c0007890001f3c0008220001edc0008d20001ed80008e7000183c00078600016b80007db00019540007ea00019880006d20002604000760000189800055d0001724000836000209000090a
  | 9 => 0x19bc0004860001b480004e000015f000045400013d00006c70001cd000051f00016440005dc00012c40006bf0001ce40004840000d8c00056f0001ec400052e0000a600007480000ce80005e00000f700005af00015240007850000fb800040d00018c800060e00016bc0005e20000f240009f8000145c00079f0001ec80006620001e600006e700015240006070001a9000057500015d00004c600016180008420001b2c0004f600015cc00050d00010100006630001b9800033d0001cfc0003e100014d80005bf00013cc000552000227800029e00018ec00070d000194c00055b00016c000056200017dc000301000164800073300018b800080b00012040006770000d540004e300020f800045b000192400044a00012f40004e50001d6c0005be00013ec0007dd00016a000048f000129000064500015140005e3000124c0003f700022740006f50000a540003b9000106400049200013000006a0
  | 10 => 0x19c80006c000022a80008fd0001adc00091c0001290000ac10001ef0000a2000018f400054e0001c7c000b3800021ac0006bf000221000061f00026640005c300020f00005cf0001a6000092c0001c4400045d0001dd80005c10001b74000a7c0001a680007a20001da0000781000222c00083d00024e80008b000021ec0002b70001bfc00064a00013700007fe00012e400058d0001f40000b560001a140008ad0001bd8000776000289000056a000155c0006c3000218c0007b20001ad00009c800011180004b30001f9c0007300002d640008ff00028480006a700024140007580001ac400064800016cc00083a00022480007f60001fdc0007f30001358000658000225400062d000234c0008b20001a6c00089600029dc00087500020e80009dc00018a40009a800021a00007ed00024900005310001a900006a6000167000099e000160c0007da00010d000093d0001fa0000a06000125800078e
  | 11 => 0x1f640009190002d3400092400021fc000b1c0001ef8000cfa0002084000c98000246c0009a30001c00000c59000309800091b00028700008d00002f6800084c00023140009470001d500008dd0001e3c0006cf00022e40008990002264000c540001c58000ac6000267400062a0002e80000a420002be0000b430002f3000077f0002b000008e90001654000b450001e0000097000021fc000d8c00023bc000a64000265800092b00034180006ea00023dc00054900025140007a200021780009e40001b54000a12000288400076500030b8000a3c0002a9c00092a00032f0000b670002320000ab10002174000a39000249c000b790002c70000a27000239c0007be00021240006fe0003024000a8d0001c2c000b600002fc4000aa9000206c000d3500022580009c60002d04000a850002fe80005140002580000b59000252c00095f00022dc000afa0001e7c000bbc0002184000a1200012b4000958
  | 12 => 0x1f38000a3e000322c000bb20001e54000ddf0002654000f810002a5c000fa6000258c000c110002140000c11000325800091f0003a24000b3d000294c0008cc0002cbc00083600024f8000c1a0002a54000780000298c000c350002ea4000d8500022f800098f00028f0000c2900038540009720002978000b4400034b000061800032640009a80001d98000be10001f94000a0a00027d0000ccd000301c000b460003318000af00002fe000067c000273800084800033a8000b2a0002a04000a350001be40009cf0002d4400090f00031e4000e8500031700008da00031f0000a460002b10000aca0002928000ba90002b70000c6f00031680009b30002ad0000b2e0002cc80007690002e34000d68000278c000b3d0003320000d570002064000bc80003344000b60000301c000c84000368400071900030d4000d650002dec00086100027b4000bf10003124000e3b0002898000cac0001b24000bde
  | 13 => 0x2014000a960002aa0000be20002334000d50000257c000ef20002f74000dba0002a70000c000002314000c18000398c0008e50002e6800092100027b00006bc000323c00085c000299c000a910002cb000063400027cc0009d50002a4c000af90002788000aa100023b800084c000376c000ad30002bd40009e000032240007ee0002a94000a0d0001fdc000a990002104000c2a0002624000d0700029e00009110002ffc00094d0002b200005a500023640006a80002dcc00099b0002f88000a8d0001c9c000c3f0002a38000929000303c000d99000309000093500028540008da00022e8000aa10002280000b590002e3c000bc9000359c0008cc00030380008f900026e00005a00002c28000a850002804000a050002d3c000b330001ce8000c590002bb8000af8000236c000cec00030640005e00002474000b830002af40009530002560000a8d0003104000c790002600000b420001bb000092c
  | 14 => 0x18900009a30002b1c0008440001e14000a2700019f40009e00001e88000c2900019a000091d00021780009010002b4c00067b00029b00006580001d6000078a000236800073a0001d240008d50001e640007010001e7c00099a000250c000888000258c0008f600022c800093a0002afc0006c800023d00006fa0002d000005f20002344000a1300018a4000a1c0001b540008120001e54000a0b00023340008970002be40007590002724000549000295400060500020440006fb000220800091b00018b800075d0001ae40008e500027e400098400021b80005c40001f4c00073e0001fcc0008510002024000a010001f580009bc000272c00074700021cc0009c6000239800056300029ec000a5b0001dc40008b70002abc0008560001e6400090200025880009380001d400009cb0002c5c0006a6000204c000adf00028e40006e600022780008900002ad0000b300001d280008d800011f800071e
  | 15 => 0x14440006e60001fb00006ec00018040006f800015b400065c0001a900006540001bb800090d00015bc00078d0001aac0004cf00017bc00054a000192400064600015340007b00000f5000047d00014cc0005900001908000675000172c0006ce0001b0c0005a70001b0c0006ec00021ac00073600014b800076b00021bc0005a4000200c00063d0001188000543000170800063d0000f540007ca00017940006d800025640007b50001e9c0002eb0001f6c00039200017e000033400019c800042b000145000065100014e000061700022200006c600015580006940001d7c00044e00013280005cf00019400004f0000193c00081700022640006c600015fc0005c5000177400029c0001dc00007dd00018800005d40001cfc00063900015000006630001aa80005e9000193000052c000223800040c00014b000093800017c40005420000fc00006f60001ea400078e00012700006e4000113c000548
  | _ => 0

private def quotientT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x2510000a310002458000c9700023480009350001c54000a3e00033d8000a2f00020b80008e100027f8000dbc0001ff4000880000278c00085a00027f0000ace0002afc0008e0000232800081900025100008e20002cd00009e200028c8000ab000026a80009f90002d2c000c3a00021b0000bfb0002ba8000aef000341800093800030340008c100022cc000761000232c00075500022c40009100002b800009f600028a0000a610002324000b1d0002c08000687000296000086800020d8000de300023080008f60001dac000da1000385c0008c800028080007f30001fec0008cc0002ad80009bc00024c8000b110002864000622000266400091100012080008ac00029bc0009fa00029700009210002870000a4900031880006b50002104000b920002a4c000d7b0001b5000096100022bc000a3300024b000080a0002da8000dbb0002544000a9900019bc0009020002ac0000a620002448000854
  | 1 => 0x2624000de40003350000b130002f60000cfd000252c000f8600039dc000ff7000303c000b700002ac0000f170002e2c000f3200030400009b300038dc000d2f00036740009d30002898000d6700036500009f60002330000be10003868000e390003118000d910003e48000bad000393c000cbe0002edc000eb900043dc000c6b0003d60000c7a000351c000dab00036ac000ab60002bbc000e960002c18000c560003170000d4f00036a8000e7d0003f04000809000334c0009060002d98000c990002eb80009b30002bac00115c0003f400008440003660000c6d0003430000d060003130000c980002d4c00100f00027800008ab0002ff8000c6c0002398000beb00028f8000b950003540000acf0003390000bf1000308c000a3800035dc000d980003488000f5c0003610000b710003034000ce800030e8000a1b000390c000d760003b8c000e000002b50000dac0003bdc000aa10002d30000dba
  | 2 => 0x316c000e62000285000103e000326c000ea60001ca40009f00002dc8000daa00026d80009c90003118000d510002ff0000c3c0002c500009380002214000a5d0003468000d7e0002c8c000df70002d6c0008d40002d300009700002778000bdc000309c000d0900030b0000feb0001b7c000e92000358c000f9c0002e180009ae00028f8000b04000277c0009db00025340006320002b30000b770002dfc000f2700037ec000c200003698000c9f00028b8000e2c0002668000c910002a4c000f170002bb00009f20002a9400102e0003448000c5c0002de8000ae800028f8000cec00031400008d8000271c000aec0002f6c000ae40002e9c000c690002230000adf00039e4000ce900032b4000bea00024b80008a300037180009a400032ec000e830002eb4000e9c0002818000af00002bf0000a2800023e8000a8800024ac000d48000228c000bba0001678000af600030180011a10002f1c000c85
  | 3 => 0x395000111500034ec000f7d0003bf000116900023b8000ee20002c8400131000034bc000d700002d34000c4f00044ac0011c300032400009b40003678000b4e0003f58000fa30002cf8000f3f0002cf0000b6e000291c000ceb0003048000e2400035fc00103500041fc000b9b00031fc000e26000340c00123900038e0000dc1000393c000f430002bc8000fd00003f98000872000343c000d3c0002bb8001263000412c000ca500041ac000e0d0003954000d880003164000c150002ea4000b4f0002e48000d02000345c0010fe0003194000c330003928000f1900044100011e100036f0000e160003470000cf00002d24000e560003608000f020003da8000cbf0002d94000e2100039b4000b0b0002c8c000d00000382c000d260003f800011710003afc000e610003704000e3c00037e8000b710003554000e5300027d8000b910003398000f1800026b8000eb40003fe000108c00035a4000ecd
  | 4 => 0x20840008a10001bc00008f7000269400085800017c80007ee0001c900008db000184c00058600020380009f10001c9400078e0001aa40004da0001a0400077b0001cfc00076f0001e240009810002224000575000214000072000021140009f800020400008c800021400009a100017100008a200023bc000a8d0001d8c00053c00021140007f6000180c00058900018600005a00001d1c0008810001fc400091c00021c800075d0002708000877000146c0007b90001a600006f7000194c000a130001b2c0005fd000161c0009d00002a68000833000207c0006de0001eb40007190001e2c00061e0001e8800075e0001cb400057b00017e80006e3000136800084c000200c0008c70001fa40007c300019dc0006b3000255800068400026f800080f0001b24000a260001fa00006d40001e1c00065e000192000069e0001d3c000972000184c0008360000c9800082d0001d48000a4e0001668000783
  | 5 => 0x2050000ac000028dc00070300024ec000bb90001ddc000bb40001f14000e1800029b80009a60001d04000c0200026d8000a7d0001c8400077c00029040008c70001cbc0009e00001c64000a2700025f000079b00016540009ce00025dc000a0a0002514000b530002fec0007af00029e4000ade0002214000c25000273800097e0002594000bbc000190c000a6e0002830000858000200400091a0002288000ae100025f4000909000352c000a1000028880007a400020b40005120001ecc00090c0002a240008d600024f4000a320002a9000083b0002434000b370002cc80009e400026d00009fb00027f400086f000195000083800024bc0008e7000217800099c0001b0c0008a800027cc0007750001818000a1c0002580000aae00030e0000b2600025f8000b0500029f80007df00027c4000735000257c0009ab00023880009c60002b48000be300020dc0009e3000241c0008eb0001dc4000994
  | 6 => 0x10600005440000bd80004590000ef40003e10000bb0000425000183c0005dd00013080003ee000114800031b0000f4000039600008cc00040f0000aec0004350001c2c00054100012a00001fb0000ac4000302000184000055200011300003e3000146000059700016780005d40000eb40005740000f8c0006fc00012f00004f100016e00003ff0000b68000562000120800036e000136c00040500018480005a10000e0800048c0001bc000047f00008840004f60001300000589000110000031c000144000041900010580005400000e6000059b00012b800041300010d400055200012e80003a70000dc40003e400012b400056f0000f2800041800012e8000550000129000051e00011ec0004ed0000fe40005c1000164800049200019b000042d000111c000744000080c00047100014a80003ec0000d2400054700010400004e80000aa800042e0000e140003f90001848000408000117000053f
  | 7 => 0x18200007840000fd80005ed00014b4000540000160c00057f0001d54000661000177000061900015540003ed00017e80004fb0000c3000069b00011fc00055e000211c0007b200013400002890000c7c0005160001eb800080f00014f00005e20001ab400074e0001fac000631000161c000653000139c0008d000017b00007d800021a400073a0000ffc0006f50001a3c0004eb000172c00059e0001f680007ae000163c00058100023140006d50000eac0005fd00017e000078700017e00003c9000187c0006aa00017ac00062900012c00007430001a7c00060d0001a0400085e0001998000638000185800049a000167000089000016b40005e1000199000065600014b800056d00015f800064e00016280008540001b9c00057400020740005cb0001938000961000121c0006820001cc00005f500016dc0007d100017c00005ec00012380005de00011d40004d20001df8000505000121c000622
  | 8 => 0x155c00060f0001ddc0005dd0001cd40005dd00018e00008d900026ec00071d000210000085e000185000060d0002358000607000122400074b00014a800077100018ec00059b00017e000042b00010cc00043b0001c9c0008d10001d640006f900019e40007c60001d340008330001a58000769000198c0007ae0001d9c0008a6000231800062500012100007fb00025540005f60001dc40008400001df800093f000182400051c00020d80006d300011d800067d0001ca40006ea0001f640005e10001f2c00056900018800006f500010f00007e30001ae80006840001d7800091200021dc00067000013c80005060001b880008b10001dd800079200019000007850001d000006760001c640007f50001e740007d50001ad800060a0001bd80007ae0002158000a4800017d00006550001a74000685000182400086a0001b10000616000191c0006440001a140005930001bc00006b20001bcc000777
  | 9 => 0x16100005ba00021240005e50001e5000072b0001bdc0008fe000263400073a0001d240007ce0001b3000063f000265c00078e00015ec0006df00016bc0007c00001a500007cf00019c400050e000162400053300020ec0008ae0001ea800064300019e00007560001b680007790001b7c0008c50001e500007430001fb00008f4000227000071b000117000077800020ec00071d0001ca400090c0001a6c0008ab0001b400004cd00022580007290000f6000076300018d40006560001f3800080b00023200005e10001f480007d0000124800077f0001d9c0007a20001ea4000911000216400071c00017d40005cc0001bf800094400022a8000859000198400088500022fc0007260001d7800086300022780007c00001c2000062b000201c0008650001ec000097c000184400079a0001b9c00060a0001ce400082a0001cb00006ec0001a1c00061500020c00006520001c280007610001dbc000684
  | 10 => 0x12e0000525000227c00044700018e800067b0001a1c00078900023340006630001d14000698000202800068100026240006b200013f400079900011e4000972000183c000763000199000054d00015900005100001c200008660001e8400066c0001edc0007a3000171000085a00017b80007d20001f000006950001b1000092a0002764000696000137000079e000223000071300019780007690001d900007e7000151400065f000260400073700018d800074c000129400053a0001fa80006d10001ca40005ac0001b740006730000d000007d50001b2800068500019500008eb00025c4000748000140400060a0001bdc0008ba00018c000072f00018300008b8000221c0007250001d6800089c0001ce00007bd0001dac00064e0001de000077900021ac0008ac00014c400071b0001b000006910001cbc0007ee000183c00078b0001c5c0005680001c200004be0001ea40007e10001e3c0007cc
  | 11 => 0xdc80003a20000cf40002f400010140003640000e280003ea000139000025000010600004510000f540002d2000125800036500009ec0004d90000d6400043a0000e980004d80000b4400026f000094400033900012280005490000a5c0003fb00013d8000462000129400038d0000c240005340000e800004b900013400004c700013c4000450000095800037500011dc0003720000b1400036d00011640004ec0000eac00040e00012ec00038400009800004fa0000e580004060000ee800029f0000e5000038d0000d4400031a0000c0c00039e0000c2400047a0000d3c0004c0000129000049f0000e5400033b0000de40005f10000edc00044e0000cd00004ef0000e780003170001314000387000105c0004310000e700002ee000149000040400011640005de0000c100003f1000125c00043f0000f000004c10000dac0003af0000f040002e10000aa80002600000f740003b1000074c000418
  | 12 => 0xcb00004420000f9000046600014e80004ce0000c1800047c00016400005820001090000492000119000044e00018880002920001370000312000108800049e0001b90000506000139800047800011e000039a00017680003d000011880003e600013e800070000012480005580001a6000064200013d800061800015280004f2000104000051000010e00005d600012b000057c00013e800073500014e80005b200014600005f400012f80002600000c980003ca0001a080006fa00017a80004880000ed800054a00014a800067c00019c000060c000144800059400011c80005d8000117000040e000105800036000015b000042c000150000071000011680004e600018280005600000f580005d800019a80005720001ae800058a00014a8000700000117000068000011280005660000ee800041200010f000051e000106800048a00013f80003da000111800066c0001c280006c8000180000042c
  | 13 => 0x10a400070800017f80005690001bc80004f5000152c00068400016c00005f3000129c0005d400014140004b00001dd800040f0001580000423000138c0006090001cbc000713000153000046500012e00006ca00014c80005e100015500005ef00014580008600001d700005970001fe40007f60001a200006bd0001f7c0007cd00018c80006e8000191c0006720001be80006be00014a000086a000187c0006c00001c6000063600018c000041c00015dc00045b00022000008790001b44000647000135000083f00018f800065c00019840006c300019480006fb0001a9c0006f900017c80005b40001bb40004860001b0800064c0001ac0000927000180c0005e400018cc0005a0000162c00063c00018e40008250001dc800065f000189c000890000186400082900018b400078c00018d4000598000179800084b000179400059b000177c0005cd00017100007060001ca80008140001afc000579
  | 14 => 0x183c0008530001e3000066e00015c400078b0001f6c0008860001ba00009ce00018140008f6000153c0004c500028500004a1000230000051c00015540005560001e340005ff0001ee40007a400019d400061a0001d680008da00021040006a80001a7400075c00019c40008a30002a5c0005fd00020100006ba00025100005bd000211400084f00019240008380001db00007810001ef00006e80002118000837000201400071d0001b5000040000018f40004a900027500007ab000275c0005fa00015980006350001b6c0007af0001e84000974000191000060d00016e400068300021a80006a60001f3800085b0001dd80007000001dcc000604000201400080d0001e080005f800019800008ec000225400078500025b800081800018a00008560001f800008520001f080008d600023e80006490001bf40008eb00022300004ca000224800083d000233c0009c2000284c0006a300019cc000838
  | 15 => 0x18240007920001cd40007550001cb0000928000245400092000023c4000abd0001af800084d0001cb00005b100027c40005a300024580005a100017e000060500028c000071600026280006ce000227800061400018700008300001de80006f400020680009500001d3c0007a4000267000091a00022f000078f00023b800078c0001b240007d30001c580008710001e140007e30001ff800078b00026e0000896000238c0007b600019b800041e000196800047c00026fc00074200028b800084500017300008d900016a40008e30001d2c00097a0001c300006cb000179400072d000214c0007ee0001fc800089d0001e2c0008c400024b80006c200025640007fa0001f180006ad0001b44000770000250c00086300024ec00080c0001ba00008f20001ddc0009b30001a1400081f000266400063100017080007da0001ec800059b00022d400079e00023a400096e00027300008ac0001ba4000628
  | _ => 0

private def quotientT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x18a400094000020e4000697000225800092200021cc0008f800024bc000b2400020640007c9000205c00076b0002f1000062600027780007540001c100007b600028d00009940002b9400085d000266400096400020600007b300022f80007d000028f400095e00021800008b50002f040009a30002a440007020002e340008120001f28000a6700023140009d400020c40009db00023d00008850002bcc00098f000242800095800019c000058b00025e400053800029a00009bb00029a40009c200018040009f90001ca8000971000239400098a00019b800070100018180009a000020400007a70002540000a5b0001ff40008b100022a800083200027600008bf000242800087c000215c000a4f00025cc000935000321400093d0001eb8000969000247c0008170001a900009fa0002b000008d20001d580009eb00028200006ad00029b80006f60002648000b1c000263800097d0001b740007d1
  | 1 => 0xb740004c800010b400042b00012740004ed00013c80003b70000f7c00035e00010b400053b0000ee800033d00015f00001fd0000e2c0003430000a9400044500011680005900000f5c00037b00010680005130000e940004510000e440003890001284000393000123000048d000155800055900014c40004a5000174c0004590000d9c00050a00010540003c000013080004ad0000bf400053e00013b80003ff00015600005f40000b8c0001c90001020000340000170c00047200014040003af000090800054c0000cd0000502000137c0004090000ad00004fb0000a9800045f00012ec0004d30001550000421000129800053a00011340005710001034000402000124c0002e700010ac0004b2000139c0003e700014200004ec0000eb8000514000111c000446000141000047c00014a40004480000f0c0005e90000e180002db000111400039700011e40004b200016280005c10000d440003de
  | 2 => 0x1c4c000755000138000083b0001cc40005bf0001f7800061d000200c0004cd00017940005c900018440005ad0001d280006530001b200004eb00014a80005770001f480006d00001c040004e00001bd00005980001e3c0005aa0001d200007310001c9400079e00023200008e2000178800081a00016740008af0001a780006e10001d6c0006d00001170000651000157400072b0001b1000057c0001b3000072c0001d380006b60001e4c00072d000115800066b000147800088c00018340007080001c6400071b00017600008240001db00006700001618000500000163c0007c00001cdc00057e000186800052000018f00006260001a040007fe00014300007e300017dc00059e0001c400006f9000212800065e00019b8000573000184c0007ec000181400091e00015d000053b00014c00007240001ae800083500023f40006000000f4c0005b000013f40005860001f800005560001330000684
  | 3 => 0x2690000a5e0001a8400086400026f000092100028b80008a500025c80006740001db40008880001dcc000878000240000088c0001e5c0007c80001b340006aa000288c0008b40001a0c00051f0001f500007970001d0c0008860002370000a0400021c800087100034c4000a5a000224c0008f3000189c000b9c0002584000a4c000257800092e0001bf400093100023880009d60001d3c00084900023180009d300023e80008540002b700009e900019c80008b400021600009fd0001f2800087700025e80007d9000264c000adc00022580006b40001f7400076f00020e40009810001e1c0006aa0001f480006b80001c5400091e000201c000a6a0001f240008eb0001930000622000234000092300026880009e80001ec40007720002464000a4c00024b4000b650001f3c00089b0002004000ac300021b0000ab800028d00009000001a88000852000212c00088400028ac0007660001970000977
  | 4 => 0x1afc000a320001a240008f20002014000808000201c000710000220800089400019940007660001f480004cb000224000072300022340003ca000134000078e000298c00095200022800007250001b6c00053200021dc0007bc0001f880006660001e9c0009580001eb80009d50001c2400086c0001e3c000b330001b6000083f00024880006980001ca00007830001a580007e300023c80008910001e44000906000212c00071e000206c0006be000116c00074e0001a2c000a2400025480008a200023c8000641000151c0009cb0001b040009c600019940008750001d400009ad0001f6400055100016f40006db00020940006a10001ed000099d000182c0007b300020bc0007c200019c4000a1d0001f34000601000249c00059c00025f00009220002198000a0d00016ac00053b0001ed800069b0001ab40008a200026d000070100019d400063700011c000067f000269c000796000241c000893
  | 5 => 0x22d4000b3000021ac0007ec0002920000a8f00026c0000a8700022f8000b3e0001d440009ae00020b00005930002a2c00094600022d80004f60001ff000080b00032b4000b270001edc000767000174400083c0001d30000a38000229400080e0001f2c0009e70002944000831000265c0009270001c68000cb60002250000aee0002a280009710001c28000a04000288400094c00025700009c700026b0000b15000235800076a000257c00081b0001bf0000754000255c0009ff00025a00008bf000297c0007ba0001eb4000ba6000199c0009c50001edc000abb0002a10000c2200025fc00080f0001bf80007e2000233000088900020dc000ac9000265400079e0001c0c0009100001db40009e000024ec0009390002b480007fc0002b54000b6900028f4000b3600019b800085600028540008790002558000a1a000278c00079f00020e00008c40001f2800085c000316c0008f20002a38000a2b
  | 6 => 0x18b0000794000106c0006c100020280006870001b340004a40001a180005b600017280004e800018dc0004540001cd00004aa00017a80003ce00010b40006a3000201c0006bb0001c340005b70001df00005030001ea80006c900019b80007a200019fc0007e90001d980007940001918000632000171c00091300015b00005850001ca400072b000138c0005c500015680007ea00019f800072200018b80007730001e840006dc0001a280005b90000b1c00066b00014340008540001cbc00063d00017800006f000014cc00085e00020600007aa000144000063400017c40007bf000192800059400017440005210001b5000053800012dc00074600015b400086a00019b400072a00015640008010001fd000061e0001e780005100001d8c0006ff000197c00090b00018bc0004d700014300005d0000151800083e000203000058200016dc0004ff0000bd80006a60001ba400072f000160c0006ad
  | 7 => 0x2018000ae20001bd800072e000253000098500023c800083e0001fa80007890001ee80008970001ec800073d000209800068500016b80007370001a100007d500028ac0009b200017240005080001e3400088900014740009c40001b1400094f0001f900008ab000312c0008a8000274c0008900001878000b3100021b40009dd00020d8000a7c0001a8800087600028140009a600018cc0008ca00021b000094900027480007fe00024440008a90001d24000831000233c00094b000252c00081100021480008f100026040009b100020540007fa0001e1800094c00023480008eb0001d1400078b00021ac00064f0001d900008e40001e04000a35000201c000838000195400072f00018480008df0002304000c1900023b80007a500025a40009c40002688000c600001e9000081700023cc0009960001b74000bfc00022e80008f5000206800085e0001ea000084500022ac00095e00021b80008c1
  | 8 => 0x1a8800050c0001c8000089500015a000082e000131000079f0001efc00098c0001a38000413000235000075b0000d9c0004e000011a40005fd00019e80004ef0001d240007770001b840005d4000162c0006af0001da80007a90001c640006690001c880006aa00019800006980000cf40007e5000212c0007870001a680005c100019e000074d00011ac00060e000164c00061f00018ac00055100026880006ef0001dfc00055b0001a5000071500014ac0007670001bcc0006c000017640006bc0001e4c0006bc0001bbc000825000224c00050d000200400066f000161c00071e00021840006790001bf40006c9000225800076d00016040004cd000160c0009130001b28000686000271400067e00015300005af0001fdc00074c00019cc0006ba00010ec00084000012a4000575000207c00059a00011c800063d000153c000849000173400085800015380005510001c7c00073e0001964000912
  | 9 => 0x1e5800068f00024b8000a450001ad000095d0001fcc0009640002044000bc4000256c00073c00023640007ab0001b280008090001ae80007ed000271400058a0001f10000a540001e440008770001d0c0009410002050000b63000254800090000021280009960001f7c0006fe00015e400093c00027ac0009750001fc00009370002b5c000a310001b6c000941000268c00080700023780007640002d44000a2800026340006e400021c80009bd0001fb000077400022e000089300021c000061a0002398000a7d000250000077900024a800062200028d800097200024bc000bcd0002e240009b600028c000086c00027d8000a4d0001e700006390002358000a6a0001abc00084500031800007b80001c540007df000221800093700020180009060001ac0000999000252c00084b0002acc0006c30001b480008760001e200007d90002694000ace0001dac0006d900025a00007880001f7c000b2a
  | 10 => 0x1d400006200002dc8000a5e0002054000a0400024e4000d9d0002e44000bb20002a040008bf000275800098f00022980007d50002050000a2000023000009340001c3800076200021c00008b30001b9c00073c00025f4000c8c0002b54000a3000020c800093100022a400098d0001a40000a9f00027fc0008cc00027300009580002b480008ef0001a600009850002a840008d1000211c00096d0002c90000b1900028dc0005d30001d500009540001c1800094800027500009b700027ac00081f0002b8c0007ea00023a00007ef00025a00007c000029380009110002930000b160002f1c000a0a000247800074c00025b8000b6100026400008560001e3c000c4b0002364000830000309c00091d000248400084600022a80008de0002058000a370002534000b66000223400082a00023b400084a0001fac00093b00025640007de000258c000aaf000226800076f0001e200009440002490000c97
  | 11 => 0x1bf400061000029f4000a180002130000a7e0002318000c270002dc8000b8e00026840008b80002374000a0c0002a140008880001f4c0008170001ef40007fa0001e4400096c00024300008e100020dc00078a0002664000afc000280400081300022d40008d700020340007d50001bc8000b6a00027300007ff0002560000a4000025740009970001e840008b600028280009b0000201c000a2300023680009ae00025c400051b0001f540008c700019e400090f000237400079900029e000098900028e0000978000298c00087000025080008110002bb4000a2a0002764000aa60002d70000aeb000232000071700026fc000b48000297c0009150001f10000acd00022c80008870002ed800094c00024c00007a10001dc00007e100022dc000ae30001fa8000a330001f3c000a340001ec800076d00020c400082100021d400088f00029380009a600028c00008240001f20000996000257c000a77
  | 12 => 0x1b8400043600024540005f50001cac0007860001d080009c200025d00008910001ec40006ec000216000076700027a800070c0001c2800075e000160c000954000162800082f0001cbc0008af000196c0006680001f68000889000212800075500022a800081d00015100007d900017a400085b00021000005d50001dc80008c000028f800069100018880008560001f240007dc00018d40008bb00024240009550001a5000061700023a800078a0001dd000076d0001aac0006430002550000682000219400067a0001e080006e7000171000070c0001d340007620001db00009fc0002b400008040001c1c0006db0001df00008b60001e480007a100015580009f50001df400085d00027dc0008e70001f5c0006360001b100006ac00020e0000883000205c0008a700012ac0007510001d2c0007b00001ac80007a20001f5c00081000025880007bf0001cfc0004d40001bcc0007d10002094000a21
  | 13 => 0x11f00003b9000146c0004d400011b80003ea0001368000550000167400047f000169c0005ef000111800047000017e80004520000fb400050c000184000045f0000c500006420000e7c0004fc0000d9800050600013bc0006d90000f0000045400015fc000533000138c0005a60000c9000075200014680005da00018280005d60001ce000052a000109400049d00019ec0004700001288000455000161c00070a000173c0004c4000115800046f00010280005900001780000480000185c0002db00011ac00054f00012bc00035200016f000034e00011ec00065b000160c0005c8000189c00055e00012f000039600014f400065300014500005730000fa40006090000df800048f0001de800046000016c00004150001188000445000195c00053e00013a40006b400013c8000515000132c00056c0000f100004920000fe000041a0001b0400049f0000ca400031a00012b000043b00011d8000637
  | 14 => 0x18780005400001cd800072600016cc000779000174c00088e0001b98000918000186c0004fe00020a8000691000166c0005180001ffc00057300023cc0004d20001cc800077b0001b800008270001a0c00052a0001e800005190001a000007a30001db40008a5000134c0004a80002148000800000241000068f00020000003e000018780005fb00013e800075200010f800064d00017f80008a30001bfc0005c10001a9400063d00016d800047a000115000055c000221000088d0001ce80007c100015180005300001f9400074700025880007cf0001e6c0006a7000191c0007480001c4c00050b000166c00068300020880007d10001f8000068400013800007920001fb00004b7000234c0006f60001c3c0005ec000250400078c00018440008a900013a400087b0001db80005740001db000054200017e0000662000136c0008b700017d800065500015280007db0001e7000091400015980006bd
  | 15 => 0x1c4400077b00025d00007ac0001de800082e0002368000a730001abc000b3800022fc000889000213c0006dc0001fd00007ab00025700007750002a5c00069c0001f10000aa20001e640008600001a840007e900021080007a500020dc0009a20001d58000aa80001c70000478000283000098f0002ac400083e0002cf00007b7000276800075e0001a640009580001de400088d0001ba4000ac3000239800073c00023a40007360001e7000065e0001e7800049f00027cc0009b1000231000081b0001bd80009e900027400006df00023e8000911000203c00087b000271c000a84000243400080b0001ee400089d00024c4000ac200028900008360001fb00008f500020d00005930002efc0008330001d0000089900029c000095800019c4000b600001d5400092300028d000083b00028180005b50001f680009ce0001f5400091f00020780008920001fa8000955000216000098e00018840008a2
  | _ => 0

private def quotientT0B5 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1e1400087f0002ce40008dc00018a8000acf0002694000cad00021c8000dc300023e0000a37000212000072400023cc0007a000031880008b9000217c00072600024d000086b00023a4000b08000201c00074a00026d0000a3800029bc000ac10001f1c00080c0001ee400093e0002e5c00079500027a40008410002f580005ae0002d7c0008790001a3c00096c0001d340008610001eb400097400029440008300002b940007e20001d7000053a00022500006ff0002ebc000a4e000294400079d0001c00000871000269c00081000028e8000c2c00023c000076b00024100008be00029d40008b600024c8000a9c00024e8000b5500028600006a2000216c000b7300028380005a20002870000a9200025900008040002d88000af90001b80000a9600027f00009b00002c340009a60002e2c0006e5000280c000aec0002acc00072b0002488000a660002a4c000b8b00028940009cb0001a40000b8c
  | 1 => 0x1f0000088200026cc00091f0001e58000b1c0002840000c110002914000cf300027cc000a2e00023cc00083f00028d000080100028e40007d2000218000062a0002cd000092400029c800095800026b80006c600022b000085600025c000090a00025500009aa0001f280007290002e280009b700028fc0007d40002c6c0007b600025140007e000020080008f40001d7000097a0001f04000a08000289800079900028c40008080001cbc0004cb0001f4c0005d20002bb80008fd0002cd00008ab0001c20000a5c00023740008ca000274c000bd000024800007bf0001f4400088100024840008f700021e0000a71000266c000b830002e7000075700027b800094a000256800058d000274c00091a00026c400089d00029d80009c20001bbc000aec000227c0009e800020bc00097a0002ab80006290001e5400092f0002620000859000248c0008b60002aa0000aae0002680000a030001d8c0008cb
  | 2 => 0x208400081d00025ac0006fa0001b80000911000264000089b000246c000cee000259c0009ab00025e8000820000241800073200027100007ab0001de800074800027b4000b2b00027ec0008cf00024280009f700022380007aa00027840007d10002d0c0009c0000242c00087f000306c0008530002aa80005eb00030500007d000023c00007c100023100009a20001c4c00084a0001cf80009540002a14000798000261c0008850001cc800057100025c00005d60002c140008e200026f80007de0001bf80007f000021800009120002450000b420001be00005f200019c40009a600024100006c100022e0000b2e0001ff0000b59000259c000883000224c0009e5000288800068c0002cb0000af900022d40008d3000306c000a1a0001fd00008ac00022180009490001ecc00079c0002cf40007dd0001ddc000a5000029ec000901000286c0007240002a10000a74000234800098f0001d700008d8
  | 3 => 0x12280005b700016fc00052100014000005610001a8000051800014600006ba0001ca00008b600015fc00042200013a8000463000143000050e00014280004db00014a800083700012180004d500011c40005b700019cc0005320001570000473000195c000450000166800062c0001a440005fa00016880005d500020080004f30001d1c00041c00013ac00044500018040004af0000e3800074800018e80004420001dc4000663000116800034800018a000035300018a80005320001c880002eb0000d54000641000140800059b000170c00063e0000e180005b5000173000058700013ec0004a8000118400056300015840007630001cc800054c000139c00061a00018c00002830001b7000068f00016ec0004a60001b84000673000146400060400015c80005870001b400004ad0001964000493000104800069b00013f00004b5000117400046d00017d000062c000175400067d0001168000535
  | 4 => 0x1d940008db0001bd0000b960001a080008af000201c00087c000276000080d00019e800077b000243c0008b00001ce80006af00027d40005fc00022bc00074d00021200007e600021a00006c20002384000939000246c00083100022e00008d0000235000095200024f4000a080001e200009340002bac0007ef00025580008ce00028c40007f80001b2000062a0001b840007cc0001b3000069c00026e80007d0000267800082e000143c0008e0000238c0005ba00022100009950001d50000b0900024ec00083f0001f140009af0002c6c00070b0001fdc0008280001ac000081b0002b0c000814000211800089900023900005d600020f000067800011c40009120001cf00006d100028ec000858000259000080c000290c0005b100019d80009e90001da0000b0d0001bf40007aa0001cc80009090001a8000078e0002330000aef0001ca80007b10001d3800075600027700008470001f680007d6
  | 5 => 0x1dcc000b700002660000c430002358000be50002a8c000b5a0002928000c090002864000b09000262400098a00027d8000b6c000347c00075b00031040008b70002ae400096c0002570000a7d00030e0000b440001d10000a90000302c000caf0002a94000b7e00030bc000b490002d4400095b00031fc000ae70002ec8000bfe0003670000ac2000295c000a910002f4c000aad0002480000ada0002c94000a520002fd8000b0d0002008000be300032a800065f0002dc8000bd000027d8000a7d0002fd00009e10002ee4000b020002d3c0007810002878000c0d0002b5c000c34000364c000aa70002834000c560002aa800082d00027ec000828000214c000b0a0001c600008a60003618000a49000303c000a6500029d000090a0002720000be300028d4000ce20003124000b010002968000b2f00020a80009650002b74000c710002c2c0009d0000304c000a6c00037c80008f90002a14000bf3
  | 6 => 0x25c8000c08000266c000d870002604000c9d00021600009be0002674000bcd0001ec000073f00030e400075d00023700009360002e6c0006430001fe800087a00029d8000c0e0002a5c000b8e00025440008c100027140008ad00023840009910002a44000bfd000236c000a840001c38000b4300034dc000b46000248400098500027cc000a9100020180007c60001b300007940001fd4000813000281c000a7b00032ac00083c0001db800094300023bc000ac70002208000c5400026c4000cd000030480008cf0002274000c9b0002c58000a1c0002384000ad50002030000a92000301c0007dd00027600009500002b2400097a00026e800086b00019e0000b8c0002af00008b00002e70000a0700022d8000579000301c0006eb00027a8000c740002414000bd400022c400078300028bc00091d0001f8c0009e10002558000aa90001f140009b4000194c0008500002974000cd90002988000bf5
  | 7 => 0x27f8000e500002ff8000d4f0002c30000f9000029e8000ce2000230400100b0002960000af50002eb80007210003208000cf400033b80006ba0002e640009a50003318000d1e0002bb4000cc50002578000b5800024d8000bc70002d88000b880002ef4000dfd00030200009400002d9c000ad30003470000d24000294c000d8d0003368000dc900023cc000b9e00032a800094900023700009890002d3c000cdf00038fc0008c900023b8000b420003250000a120002de0000cb90002b88000b1700031d0000b380002b80000cf600029940009d80002d0c000df30003604000ed30003a18000c1100030dc000b640002a28000bd10002c3c000a0c0002df8000c720001f64000afc0003268000a52000286800093100033a00009d9000311c000fc40002ddc000c740002cbc000b7c0003224000ac20002da8000c3d0002a6c0009b70002dd4000b660002860000c0e0003690000d030003140000e72
  | 8 => 0x1c2c0006ad00014c80008470001c7800076d0001cf400063100017dc00078b00018c8000554000212c000519000149c0005a90001cd000046b0001b0c00058500019640007f70001ddc0007e90001f780005ee0001f9c0006940001e440007f100020100008e000017e40006e0000175c00071e00022d00007ba00019100005590001e6c000689000163c00055400014a800068d000185c00065b0001e780006bd0001fd400060300014d40006c500010d000062d0001a4400083f0001bdc0007b30001c980005f100018e80007e00002240000748000175800071100016ec0007390001f780005070001b0c0006140001d280005d7000187400052300013b80008990001cb0000643000210800073e0001b080004e700021300005910001d1400072f00016240008730001db800048700019f4000641000125000063f00018c400088e000184c00061300011500006b90001bbc00090500018cc000716
  | 9 => 0x1a640007b6000204c00089a0001d4c0009a7000278000082c0001528000bb60002b640009d10001f2400062200018a80008e500022d40006f7000293c00066c0001d78000ab70001df8000938000220c00084900015e00009a100027240009d00002288000a2d000223000075b000234400088500022740009380002154000966000271c0008990001b940008de00029e400080e0001d9800077c0002660000919000254c0007900001d7800093500024a00005e7000269c000901000228400074e000271800094c00027e00006e30001c140008080001900000a610002640000a710002c5c00080a00022e80007e200022540008aa000227000062900020900008e10001a000007a00002af40007a10001c440007f1000215c0009360002388000a43000243c0009ac00028100007a400025f400075000019ac0008370002134000a3c00026680008d200027080007f200024f400091200024e40009e4
  | 10 => 0xd9c0003fe0000de40004250000e380003d20000a3c0004d800010a40003ca00005f400029600012880003820000a840004090000bfc0003740000b6c0002ae0000d140005490000d900003a40000cf800051600010800004220000b1800031b00010680002460000acc0002e500005a40004ce0000d100004ed0000e4400049f00012700003ed0000e80000343000082c0003160000bec0002a6000134000034d00011b0000364000152000035200013680004d60000ba000028d00011a80003ce000099c000559000146000034c000148c00037900010500002c80000aec00044e00011900002ff000093c0003ea00011a00003fb00012a000047d0000e040004ae00009100004d900010680003d400011a000039c00010440004410000b240002a50000d900004210000c600004000000e780004060000e7000051200007680005a20000ee400041f0000f4c00031e000110c00030a0000a440004eb
  | 11 => 0x12600004e9000138c00076d00013b000050d000179000072c000184800070a00010e800053e00018b00004f500015f800065900014580005a20001c6000043a00011e400084000017c80005b5000129c00077400012280005dc0000ee800034f000199c00045400016c80002e60000f940006a6000137000064800018340006230001b7c00076000016a000045f0000dc400043000014c00004200001b800004cd00019c40005170001c7c0004d700022f000072500011980003630001b2800052000010a00009330001b000003b00001adc0006c900017140005cb00015100006cd00019700006b600014f400055e00018340007180001e6c0007590001348000661000105800053000015100005d100015980004f3000191c0006cd00014e00004b300012d00005ae0001188000551000152c0006230001ac40006b20000a5000069a000182000060600015a40002e300019fc0003c100013780005ee
  | 12 => 0x132c0004d30001ea00007140001a2000050700018e00009c900026c000082900019c40007ac0001e1c0007080001f1000070e000161c00087300019400007250000d240006510001ae400055d00018a800063f0001b1c00085a00017b000058900018e800050600016e40005fd000140c00079b0001d480006450001e2c000824000243000078100018580006d80001f6c0004aa0001d3c0007360001b7c00072700019240005850001bfc0005d20001fd40008350001494000425000229400078500019c40007820001b4c00059800014d00007530001e600005430001a8c00082d00020c00006350001348000541000201c00084b000222c00085d00015a40007c30001b640006b300020b80008360001d6800069c00018a400074800014900006d60001e180007760001c300006ea00016e80008590001ffc000869000115c000846000198800079b0001efc0004f800017200005f20001c680006f7
  | 13 => 0x12f000045300021900007b30001efc0006470001ba0000a2400027c000097600019980007660001ecc000788000240400072800018440008030001b740007bc0000f9c0008e30001e380006c10001de40006bc0001fe80009570001b3400059c000195c00058c000163c0005b30001bb40008cd000232000069400022f8000763000227800084b00017780007bf000207400055b0001f080009210001cf80008680001b4000049c0001dac0007130001c2000089600015800004c8000220400095300020800007ae00020cc00065400017e40007d10001e3c000724000223800088800024180006df00018400005190001e8c0009f500023e00008f000013f400087200020e80007df0001fa80008c500022000005db0001ac000074d0001b5000075c00021a400085e000205400087e00016ec0007e8000226c0007b500014e40007c10001c7800076f00024bc00060600017780006df0001f200006c8
  | 14 => 0x162000044c00021b000056f0001a9c0005df0001c680007bd0001f5400073400017f00006280001f3c0006da00024580006bb00017540006e0000126c0008710000fa40006fc00017bc0006c800018e800051400017ac0007190001e640005790001d680005cc000108c00077000015400006e90001d2c0005a90001954000840000252800069f00016400006e70001bf800073f00018340007ae0001bb00006f200015e40005b3000209c0006630002038000699000100c00039700022bc0007bd0001a3c00062e0001c940005ac0000f940007ed00019e800059000018b40007f800021640005c5000137c0006010001ecc0007760001a6c00079000014940007f40001f540006690001b400008540001e200005fb0001c5c00067200018d00006bd000220800066b000164c00073800016240007240001d7000075300016640008120001cc40005c90001d4000041900019340007770001df000070f
  | 15 => 0x9180001bf0000ad400031b0000cf00002630000b4800038a0000c3000033f0000b180003aa0000c3800033c0000dac0003150000b000002c30000fb400033c000084800039d0000cd80002b100009fc0002da00007fc000340000091c0001d20000e8c0002ab0000b940001b400009300003460000b180002d600010400002a90000d740003550000c940002390000a7c0002ae0000a000003250000e600003280000a1c00029b0000c580002370000d040003f30000af80001850000d680002f30000b400003f70000af80001f100009a400031e0000a0000033c0000a840003370000bd00003cf00009fc0002e100009bc0003d70000d2c000395000088800038f0000b6800029f0000b740002dc0000a7c0002a10000b8c0003090000cc400033800009b0000338000091400032f000095c0002d90000cc000035600009940002c10000dd40002420000878000181000096c00026300008f0000309
  | _ => 0

private def quotientT0B6 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0xf800003d300010400003940000a2800030d0000aec0005540000f7400033d00009d40003490000c100002220000b980003060000b600003fc0000d700002d60000eac0003b7000090c0003f200009e800045000013580002e30000a5c0002d7000103c0002a40000ac40001e10000d3c00031e000110c00035b0000ac00004230000d3c000329000081400027f000075c0003800000ebc0003d700010e40002cf0000e8800034f0000fd800029f0000f180003510000b8c0002d10000fec0002d5000087c00045d00011200002cf0000f9400036e0000ae400030f00008780003940000b6c0002b30000a54000429000100800028f0000fb40003660000cb00003bc0000bd00003cc0000c94000379000136c0003a20000eac0004af000078c00028e0000d380003aa0000e0c0002eb0000db40003930000f480003fa0000b6000044c0000a1c0003090000eb800045c0000cd80003a30000dfc00039f
  | 1 => 0x178c000502000165800057e0000dac000418000153000080500013f8000557000114400057500010d400031a00014900004d200012180005ba000186c00046f000138400059c0000f780005160000d7000060000014900003de0000e7400038f00017c800048e00014540002bf0001684000469000187c00047100013cc0005c500016180005a40000e4c00030e0000a5000055100013c000052900016e800040100016c80004cf000183c00037d00017cc00047400013a80003dd000173000041c0000cec00073d00015ac0003da000160000056c00010800004d600010000004c9000107c000555000115c000655000187c00041b00018cc00057c00014840005690001184000461000121c00047d0001614000558000171c0006d10000e9c0003e3000117800051500013980004e500014c80004e200019180005ef00013600005bd0000e7000047f000134c00057200012d80005240001418000497
  | 2 => 0x1bec000635000197c0006090000f2c0006200001b440009ee0001c500008be0001488000792000168c0003b50001fd800056d0001da400068500017bc0004d600015f40005980001abc00066200019600005e300019a400061100019d80004bc0001d6c00054900015a80006180001e8c0004b20001de80005040001c400006110001ec80008a900013fc0005d500010440006d000018800004e10001f700005490001ed80005df0001b7c0003d10001c440005490001b7800057000022fc00056a0000d5400071c00017100005d30001ab8000716000189400043e000112c0004d80001820000590000177c0008a00001f680004720001d6c00051b0001e5400073f000161800056c0001aa00006100001b3800061a0001f1800084b00013d40004480001af40005be00018280007be0001c8000067a0001e880007c20001eec0005ee00019400007370001ee400081f0001a5800058200013b00006a2
  | 3 => 0x1c9000059600017d000070e00010d40006c0000209c000a9100020980009a700017c00007a700019000004bd00023c40005ca00020440006b9000195c0005110001e080005f800020380006a90001dc400059e000185c0006810001b48000530000217400075200019a80005f6000241400061e000230c0005280001cfc0006f50001cfc000877000139400063500012740007a30001a7c0005c6000239c0005f9000215c0006100001d040004680001b380004bc000203c0005f2000234c00066a000110c00085200014f80006880001bb00008230001a9c000536000143800056d00018b8000624000187400096b0001e780005c80001dcc000564000204400079a000179c0005d00001b780005b10001e5400061900020cc000886000162c0004f90001c800007c000019280007f700020f40006760001c4000078e00022dc0006150001c400007270001f080008530001b400006c50001770000685
  | 4 => 0x228c0007c000020c00005c700015680006ca00020ac000a3f0001f90000add00019ec0007850001d1000057f00023a40006fb0001e840007320001cd800058900020a80006d900021d000087b0001f3400073d0001bb00006f00001d7800055e000299c0007f70001d340006e600027e000057e00025440004b800022340007050001c10000951000192c00075100013280007f90001fd800067e00028d40007d50001bcc0007dc0001bd400052e00021e800055c0001f3400065e00023ac00073b00016500007590001758000771000196c0008c3000167800055500012fc0006d600014ac00062a0002040000b4c0001ecc0006180001cfc00058a000212c00091b0001f6c0007080001b5c00078e00024e80008ac00028c000089c000184c0005320002044000760000175c00085b000271400076900021000007cc0002a400006aa000235000059900020300009730001a2c0007360001a1800070c
  | 5 => 0x13c000037d0001204000354000089000039e000112000050f0000bd40004a50000efc0005100000bf40002590000ef40002a30000c6800036f00011b80004000000e800003910000b2000038f0000d1800037f0000c1c0003000000d18000283000136400031e0000dfc00030400012c800021500010e80002f1000114c0002c70000e880004ab0000cdc00022700008c400044c0000e4000043400011b40003770000e540004070000df80001cb0000d1c00036100010900002360000fe8000307000097400042c0000a9c00031d0000d280004030000b0c0003950000a6400028600008ec0004330000e940004ed00010440002e80000f300003050000f7800042500010a80002bc0000a0400030a0000e340003d2000126000053f0000db400026b0000cf80003530000fdc0003d70000fd00002b900013c000040100012a80002e30000a9800028f0000c340004570000d2400047c0000ccc000333
  | 6 => 0x12ec00074100013bc0006ac00015d40003f800019080006f100018bc0005990000e080006130001934000570000114c00055d000187400045100014800004ce000168000068d0001cf000062800013f800071500016d800052b00017a80004aa000196400043a00013d40004f20000ecc0005ca0001534000648000175c0006cd0001c340005d6000137c0003660000fcc0004a700015800004770001c980003ad0001cb000056300018680005fb00019080005da000115000046400018f800060600013780008560001bc80004db00019ec00061c0000f4000048100011240007d5000176400067a00015a400054f00014740005580001e040005c40000e7c00076900014680006b4000155c0005300001ea400068a00014140005cd0000a6c000578000105c00066e00013cc000444000122c0006ab000188800070d000199400076600014d4000388000103000036600011980003ea00015f800069a
  | 7 => 0x1860000a030001a0c00076a000204800078500025b0000aac0001dd80009ad00017f00009320001ff800088b0001e140008c800021580005e900024340006510001f5000085500026500009030001d1400091900011500006f70001f4c00055f000214c0005b900024a40005790001b000006560001bcc00090700026c0000951000254c000788000258c0005a90001a7000075d0001c6c0008630002590000604000262c0008190002748000766000285000091b0001ec40004a5000232c0007580001ae4000a320002d14000746000219000078c00016480008e30001efc000a2c00018880008cf0001bc80008a900017400007e5000293800091d00019dc00098400018480007e00001ae80007b200025400008f50001cac00090e000184400077e00016a400073e0001bc00006a30001b6c000a1b0001f900008a60001bb4000a8f00025e00005740001e940006040001e6000056e00022c4000a6d
  | 8 => 0x1c7c0009940001b1800076f0001b680006fc000163c0009300001ae40006840000e4400056e000215000067600016000007d20001ad800050600010280005d90001ca40008d900020c80008240001d340007740001eac00077200018440006ff0001e040004ee00012880007600000e8400084a00019d400097200019cc0008420001ed00006f800017a000064800013a000064500019b800063a000200c0005cc000252800075c0001fb80006ed000198800083200013440006fa00022a00007ff00014d00008120002068000701000215c0007120001d700005c300014f80009440001e7800051200014280007900001d1c00075800022500008e800014580009a400013680008cb00018bc0007b500023100006bc0001cb80006c9000139c0005090001c6c00086f0001a200005e50001b50000718000183c0009ba00019f00009ac00019e40006f900014a800064f0001ae00007000001628000859
  | 9 => 0x20b80009eb00022640008dc0001c540008d6000226c000e380002280000d2e000182c000750000227c0007800001e10000adb0001bf8000688000267c00061400025e8000ad900028b800089b0001d18000bcd000164c0009910001bcc00073600022f400060800024f000054c0001f3c0009d900017b400097f000241c0008e900023ac0009a10001ba40008280001db400059d000217400062a00021f00008aa00029c00008b400026940007030002db4000a090001d4c0006f000025fc00067c0001ba0000a9000026800007c6000245000093b000241800099700026a4000bac000227800099c0001d380007c900021d0000a1b0002c3c000b310001d1c000a31000135c00090f0001ef000087c000289800096300022700009a500022a400072a00022c40008df00018fc0007e5000219c00093600025840009d700018300009990001fa4000a61000239c0006d40002b2c00082b0002880000a6c
  | 10 => 0x1df000080a00019200006280001c48000646000196400072100013f000060f0000e9c0004be00019b000050a000135800067700015c400044a00014180005fd0001b580006c20001bc00008120001c780006bd0001cb000071900014ec0006be0001b0800059c00014fc000515000123800054800019f00007bb000157000060d0001b280006fe00013d80003f7000101800069f00019bc0006910001ea40005770001b400006b80001b04000651000126000074f000118000056200019d000071300013f800078300017dc0006500001da40006d0000134800056800015e40007bb000179000057a000152c000756000184400055a00016ac00060c000127c0008ea00013300007cb00015a80006bc0001f8c00059c00019d400060600012c00004a200017380007d70001a9000051200019140005840001b180007d100019140006ff000188c0004e10000e4800063e000163c00065e00013740006fc
  | 11 => 0x23cc00087f00020f40007f50001a5c0009330002724000b9a0001d40000a580001f280008e50001ecc0007310001bb80008bc0001cbc00074a0002ae800074e000236000099f000222c0008d00001da80009bb00012f800083a000147400052a00025ec00076c00029600004df00021740007610001b9000086b00022540008010001f2c000a310001ad80004dd00018b80007930001e7c0006ba000245c0006ce000234000091c00025400007140002ad8000a080001d7c00049f00025300007740001c44000a98000246800060f00022bc00092e00018b00009a00001e3c000937000192400093d0001efc00091c0001b780007ed00028f400097c00019640008f70001aac0006b500017580008330001fcc00096600022a8000a410001d040007b80001db8000828000176c000664000241800086800026140008e8000144800097200024940006dc0001e9400069400022d000073800027c80007ff
  | _ => 0

def quotient (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => quotientT0B0 i
  | 1 => quotientT0B1 i
  | 2 => quotientT0B2 i
  | 3 => quotientT0B3 i
  | 4 => quotientT0B4 i
  | 5 => quotientT0B5 i
  | 6 => quotientT0B6 i
  | _ => 0

def productCheck (i : ℕ) : Bool :=
  let terms := atRow points 5 3 4 5 i
  decide (sparseDot terms (fun _ => 1 : _ → ℕ)*32 < 67108864) &&
    (sparseDot terms (fun j => borderWord j.val) == 67108864^i+31*quotient i)
end ThinSixB3

namespace ThinSixB3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt0 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 0 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt8 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 8 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt16 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 16 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt24 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 24 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt32 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 32 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt40 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 40 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt48 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 48 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt56 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 56 8 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB3

namespace ThinSixB3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt64 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 64 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt72 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 72 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt80 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 80 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt88 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 88 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt96 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 96 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt104 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 104 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt112 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 112 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem WordsAt120 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 120 2 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB3

namespace ThinSixB3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt0 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 0 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt8 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 8 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt16 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 16 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt24 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 24 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt32 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 32 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt40 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 40 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt48 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 48 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt56 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 56 8 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB3

namespace ThinSixB3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt64 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 64 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt72 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 72 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt80 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 80 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt88 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 88 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt96 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 96 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem QuotsAt104 : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 104 4 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB3

namespace ThinSixB3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt0 : TensorBorder.spanRange (fun s => productCheck s = true) 0 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt8 : TensorBorder.spanRange (fun s => productCheck s = true) 8 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt16 : TensorBorder.spanRange (fun s => productCheck s = true) 16 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt24 : TensorBorder.spanRange (fun s => productCheck s = true) 24 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt32 : TensorBorder.spanRange (fun s => productCheck s = true) 32 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt40 : TensorBorder.spanRange (fun s => productCheck s = true) 40 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt48 : TensorBorder.spanRange (fun s => productCheck s = true) 48 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt56 : TensorBorder.spanRange (fun s => productCheck s = true) 56 8 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB3

namespace ThinSixB3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt64 : TensorBorder.spanRange (fun s => productCheck s = true) 64 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt72 : TensorBorder.spanRange (fun s => productCheck s = true) 72 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt80 : TensorBorder.spanRange (fun s => productCheck s = true) 80 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt88 : TensorBorder.spanRange (fun s => productCheck s = true) 88 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt96 : TensorBorder.spanRange (fun s => productCheck s = true) 96 8 := by unfold TensorBorder.spanRange; decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem ProductsAt104 : TensorBorder.spanRange (fun s => productCheck s = true) 104 4 := by unfold TensorBorder.spanRange; decide +kernel
end ThinSixB3

namespace ThinSixB3
open TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem allWords : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 0 122 := (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 0 64 58 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 0 32 32 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 0 16 16 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 0 8 8 WordsAt0 WordsAt8) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 16 8 8 WordsAt16 WordsAt24)) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 32 16 16 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 32 8 8 WordsAt32 WordsAt40) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 48 8 8 WordsAt48 WordsAt56))) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 64 32 26 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 64 16 16 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 64 8 8 WordsAt64 WordsAt72) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 80 8 8 WordsAt80 WordsAt88)) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 96 16 10 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 96 8 8 WordsAt96 WordsAt104) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 32 108 (borderWord s) = true) 112 8 2 WordsAt112 WordsAt120))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem allQuots : TensorBorder.spanRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 0 108 := (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 0 56 52 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 0 24 32 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 0 8 16 QuotsAt0 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 8 8 8 QuotsAt8 QuotsAt16)) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 24 16 16 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 24 8 8 QuotsAt24 QuotsAt32) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 40 8 8 QuotsAt40 QuotsAt48))) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 56 24 28 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 56 8 16 QuotsAt56 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 64 8 8 QuotsAt64 QuotsAt72)) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 80 16 12 (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 80 8 8 QuotsAt80 QuotsAt88) (TensorBorder.mergeRange (fun s => TensorRadix.smallDigits 67108864 1048576 108 (quotient s) = true) 96 8 4 QuotsAt96 QuotsAt104))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem allProducts : TensorBorder.spanRange (fun s => productCheck s = true) 0 108 := (TensorBorder.mergeRange (fun s => productCheck s = true) 0 56 52 (TensorBorder.mergeRange (fun s => productCheck s = true) 0 24 32 (TensorBorder.mergeRange (fun s => productCheck s = true) 0 8 16 ProductsAt0 (TensorBorder.mergeRange (fun s => productCheck s = true) 8 8 8 ProductsAt8 ProductsAt16)) (TensorBorder.mergeRange (fun s => productCheck s = true) 24 16 16 (TensorBorder.mergeRange (fun s => productCheck s = true) 24 8 8 ProductsAt24 ProductsAt32) (TensorBorder.mergeRange (fun s => productCheck s = true) 40 8 8 ProductsAt40 ProductsAt48))) (TensorBorder.mergeRange (fun s => productCheck s = true) 56 24 28 (TensorBorder.mergeRange (fun s => productCheck s = true) 56 8 16 ProductsAt56 (TensorBorder.mergeRange (fun s => productCheck s = true) 64 8 8 ProductsAt64 ProductsAt72)) (TensorBorder.mergeRange (fun s => productCheck s = true) 80 16 12 (TensorBorder.mergeRange (fun s => productCheck s = true) 80 8 8 ProductsAt80 ProductsAt88) (TensorBorder.mergeRange (fun s => productCheck s = true) 96 8 4 ProductsAt96 ProductsAt104))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem rect : CriticalTensor.RectBorder 6 3 4 2 5 6 := by
  apply rect_of_onto points 5 3 4 5
  · decide +kernel
  · apply onto_of_certificate points 5 3 4 5 borderWord quotient
    · intro j
      change TensorRadix.smallDigits 67108864 32 108 (borderWord j.val) = true
      simpa only [Nat.zero_add] using allWords j
    · intro i
      change TensorRadix.smallDigits 67108864 1048576 108 (quotient i.val) = true
      simpa only [Nat.zero_add] using allQuots i
    · intro i
      have eq : productCheck i.val = true := by simpa only [Nat.zero_add] using allProducts i
      simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at eq
      exact eq.1
    · intro i
      have eq : productCheck i.val = true := by simpa only [Nat.zero_add] using allProducts i
      simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at eq
      exact eq.2
end ThinSixB3

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro m r hm hr input
  exact TensorBorderPropagation.six_propagation_of_small ThinSixB2.rect ThinSixB3.rect
    (by omega) hr input
