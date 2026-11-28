import TensorThinChartStep

/-! A local group of slices owns one distinguished new tangent point per
slice. The U coefficients of all other points stay independently available
in each slice. Only the four coefficients of each old point are shared. -/
namespace TensorSliceBlock

structure Point (B C : Type) where
  Y : Fin 2 → ℂ
  y : B → ℂ
  Z : Fin 2 → ℂ
  z : C → ℂ

structure Old (A B C : Type) where
  x : A → ℂ
  y : B → ℂ
  z : C → ℂ

def Hits {A I B C O : Type} [Fintype I] [Fintype O] (own : A → I)
    (P : I → Point B C) (D : O → Old A B C) : Prop :=
  ∀ (K : A → Fin 2 → Fin 2 → ℂ) (L : A → Fin 2 → C → ℂ) (R : A → B → Fin 2 → ℂ),
    ∃ (U : A → I → ℂ) (V W : A → Fin 2 → ℂ) (v : A → B → ℂ) (w : A → C → ℂ)
      (S T : O → Fin 2 → ℂ),
      (∀ i j k, K i j k = (∑ t, U i t*((P t).Y j*(P t).Z k)) +
        V i j*(P (own i)).Z k + (P (own i)).Y j*W i k) ∧
      (∀ i j k, L i j k = (∑ t, U i t*((P t).Y j*(P t).z k)) +
        V i j*(P (own i)).z k + (P (own i)).Y j*w i k +
        ∑ s, (D s).x i*(S s j*(D s).z k)) ∧
      (∀ i j k, R i j k = (∑ t, U i t*((P t).y j*(P t).Z k)) +
        v i j*(P (own i)).Z k + (P (own i)).y j*W i k +
        ∑ s, (D s).x i*((D s).y j*T s k))

def Feasible {A I : Type} (B C O : Type) [Fintype I] [Fintype O] (own : A → I) : Prop :=
  ∃ (P : I → Point B C) (D : O → Old A B C),
    (∀ i, (P (own i)).Y 0 ≠ 0 ∧ (P (own i)).Z 0 ≠ 0) ∧ Hits own P D

private def expand {B C : Type} (P : Point B C) : Point (Option B) (Option C) :=
  ⟨P.Y, Option.elim' 0 P.y, P.Z, Option.elim' 0 P.z⟩

private def expandOld {A B C : Type} (D : Old A B C) : Old A (Option B) (Option C) :=
  ⟨D.x,Option.elim' 0 D.y,Option.elim' 0 D.z⟩

private def extra (B C : Type) (t : Bool) : Point (Option B) (Option C) :=
  if t then ⟨(fun j => if j=1 then 1 else 0),0,0,(fun k => if k.isNone then 1 else 0)⟩
  else ⟨0,(fun j => if j.isNone then 1 else 0),(fun k => if k=1 then 1 else 0),0⟩

/-- Adding one index on each long axis costs two foreign U coefficients per
slice, independently of the number of slices and old points in this group. -/
theorem grow {A I B C O : Type} [Fintype I] [Fintype O] (own : A → I)
    (cert : Feasible B C O own) :
    Feasible (Option B) (Option C) O (fun i => Sum.inl (β:=Bool) (own i)) := by
  obtain ⟨P,D,hp,hit⟩ := cert
  let P' : I ⊕ Bool → Point (Option B) (Option C) := Sum.elim (fun t => expand (P t)) (extra B C)
  refine ⟨P',fun t => expandOld (D t),hp,?_⟩
  intro K L R
  obtain ⟨U,V,W,v,w,S,T,hK,hL,hR⟩ := hit K (fun i j k => L i j (some k)) (fun i j k => R i (some j) k)
  let vf (i : A) := R i none 0 / (P (own i)).Z 0
  let wf (i : A) := L i 0 none / (P (own i)).Y 0
  let uf (i : A) (t : Bool) := if t then L i 1 none-(P (own i)).Y 1*wf i
    else R i none 1-vf i*(P (own i)).Z 1
  refine ⟨fun i => Sum.elim (U i) (uf i),V,W,fun i => Option.elim' (vf i) (v i),
    fun i => Option.elim' (wf i) (w i),S,T,?_,?_,?_⟩
  · intro i j k
    simpa [P',expand,extra,Fintype.sum_sum_type] using hK i j k
  · intro i j k
    cases k with
    | some k => simpa [P',expand,extra,expandOld,Fintype.sum_sum_type] using hL i j k
    | none =>
      fin_cases j
      · simp [P',expand,extra,expandOld,Fintype.sum_sum_type,wf]
        field_simp [(hp i).1]
      · simp [P',expand,extra,expandOld,Fintype.sum_sum_type,uf]
  · intro i j k
    cases j with
    | some j => simpa [P',expand,extra,expandOld,Fintype.sum_sum_type] using hR i j k
    | none =>
      fin_cases k
      · simp [P',expand,extra,expandOld,Fintype.sum_sum_type,vf,(hp i).2]
      · simp [P',expand,extra,expandOld,Fintype.sum_sum_type,uf]
end TensorSliceBlock
#print axioms TensorSliceBlock.grow
