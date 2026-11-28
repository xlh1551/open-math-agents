import TensorGenericDefinition

/-! Coordinate restriction preserves rank bounds over a ring. For complex
tensors the generic rank is monotone in all dimensions, in any tensor order.
Credit: @xlh1551. -/
namespace TensorDimensionRestriction
open Holor Arxiv.«0805.3777»

private theorem bounds {is ds es : List ℕ} (h : List.Forall₂ (· ≤ ·) ds es)
    (q : List.Forall₂ (· < ·) is ds) : List.Forall₂ (· < ·) is es := by
  induction h generalizing is with
  | nil => exact q
  | cons ha _ ih =>
    cases q with
    | cons hi tail => exact .cons (lt_of_lt_of_le hi ha) (ih tail)

def includeIndex {ds es : List ℕ} (h : List.Forall₂ (· ≤ ·) ds es) : HolorIndex ds ↪ HolorIndex es where
  toFun q := ⟨q.val,bounds h q.property⟩
  inj' := fun _ _ eq => Subtype.ext (congrArg (fun z : HolorIndex es => z.val) eq)

def restrict {K : Type} {ds es : List ℕ} (h : List.Forall₂ (· ≤ ·) ds es) (T : Holor K es) :
    Holor K ds := fun q => T (includeIndex h q)

private theorem restrict_pure {K : Type} [Mul K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) (T : Holor K es) (pure : CPRankMax1 T) :
    CPRankMax1 (restrict h T) := by
  induction h with
  | nil => exact pure
  | cons h hd ih =>
    cases pure with
    | cons u v hv =>
      let head := List.Forall₂.cons h (.nil : List.Forall₂ (· ≤ ·) [] [])
      have eq : restrict (.cons h hd) (Holor.mul u v) = Holor.mul (restrict head u) (restrict hd v) := rfl
      rw [eq]
      exact .cons _ _ (ih v hv)

private theorem restrict_rankMax {K : Type} [Mul K] [AddMonoid K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) {r : ℕ} (T : Holor K es) (bound : CPRankMax r T) :
    CPRankMax r (restrict h T) := by
  induction bound generalizing ds with
  | zero => exact .zero
  | succ n u v hu _ ih => exact .succ n _ _ (restrict_pure h u hu) (ih h)

/-- Coordinate restriction cannot increase the CP rank of any tensor. -/
theorem cprank_restrict {K : Type} [Ring K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) (T : Holor K es) : (restrict h T).cprank ≤ T.cprank := by
  classical
  have bound : CPRankMax T.cprank T :=
    Nat.find_spec (p:=fun r => CPRankMax r T) ⟨es.prod,Holor.cprankMax_upper_bound T⟩
  exact Nat.find_min' _ (restrict_rankMax h T bound)

/-- Extend a smaller tensor by zero outside its original box. -/
noncomputable def pad {K : Type} [Zero K] {ds es : List ℕ}
    (_h : List.Forall₂ (· ≤ ·) ds es) (T : Holor K ds) : Holor K es := by
  classical
  exact fun q => if valid : List.Forall₂ (· < ·) q.val ds then T ⟨q.val,valid⟩ else 0

theorem restrict_pad {K : Type} [Zero K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) (T : Holor K ds) : restrict h (pad h T) = T := by
  funext q
  classical
  change (if valid : List.Forall₂ (· < ·) q.val ds then T ⟨q.val,valid⟩ else 0) = T q
  rw [dif_pos q.property]
  exact congrArg T (Subtype.ext rfl)

private theorem pad_mul {K : Type} [MulZeroClass K] {a b : ℕ} {ds es : List ℕ}
    (hab : a ≤ b) (hd : List.Forall₂ (· ≤ ·) ds es)
    (u : Holor K [a]) (v : Holor K ds) :
    pad (.cons hab hd) (Holor.mul u v) =
      Holor.mul (pad (.cons hab .nil) u) (pad hd v) := by
  classical
  funext q
  obtain ⟨l,hl⟩ := q
  cases hl with
  | @cons i _ is _ hi his =>
    by_cases ha : i<a <;> by_cases hr : List.Forall₂ (· < ·) is ds <;>
      simp [Holor.mul,pad,HolorIndex.take,HolorIndex.drop,List.forall₂_cons,ha,hr]

private theorem pad_pure {K : Type} [MulZeroClass K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) (T : Holor K ds) (pure : CPRankMax1 T) :
    CPRankMax1 (pad h T) := by
  induction h with
  | nil =>
    have eq : pad (List.Forall₂.nil : List.Forall₂ (· ≤ ·) [] []) T = T := restrict_pad .nil T
    rwa [eq]
  | cons hab hd ih =>
    cases pure with
    | cons u v hv =>
      rw [pad_mul hab hd u v]
      exact .cons _ _ (ih v hv)

private theorem pad_add {K : Type} [Ring K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) (u v : Holor K ds) :
    pad h (u+v) = pad h u + pad h v := by
  classical
  funext q
  change (pad h (u+v) q) = pad h u q + pad h v q
  by_cases valid : List.Forall₂ (· < ·) q.val ds
  · simp only [pad,dif_pos valid]; rfl
  · simp only [pad,dif_neg valid,add_zero]

private theorem pad_rankMax {K : Type} [Ring K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) {r : ℕ} (T : Holor K ds) (bound : CPRankMax r T) :
    CPRankMax r (pad h T) := by
  induction bound generalizing es with
  | zero =>
    have eq : pad h (0 : Holor K _) = 0 := by
      funext q; simp only [pad]; split <;> rfl
    rw [eq]; exact .zero
  | succ n u v hu _ ih =>
    rw [pad_add]
    exact .succ n _ _ (pad_pure h u hu) (ih h)

/-- The same tensor embedded by zero padding has exactly its original rank. -/
theorem cprank_pad {K : Type} [Ring K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) (T : Holor K ds) : (pad h T).cprank = T.cprank := by
  classical
  have bound : CPRankMax T.cprank T :=
    Nat.find_spec (p:=fun r => CPRankMax r T) ⟨ds.prod,Holor.cprankMax_upper_bound T⟩
  apply le_antisymm
  · exact Nat.find_min' _ (pad_rankMax h T bound)
  · have rev := cprank_restrict h (pad h T)
    rwa [restrict_pad] at rev

theorem rank_range_subset {K : Type} [Ring K] {ds es : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ds es) :
    Set.range (fun T : Holor K ds => T.cprank) ⊆ Set.range (fun T : Holor K es => T.cprank) := by
  rintro _ ⟨T,rfl⟩
  exact ⟨pad h T,cprank_pad h T⟩

/-- On any fixed number of axes, increasing dimensions cannot lower generic
complex rank. The preimage of the smaller generic open set is open and nonempty. -/
theorem generic_mono {ds es : List ℕ} (h : List.Forall₂ (· ≤ ·) ds es)
    {r s : ℕ} (small : IsGenericRank ds r) (large : IsGenericRank es s) : r ≤ s := by
  obtain ⟨U,hu,du,rankU⟩ := small
  obtain ⟨V,_,dv,rankV⟩ := large
  have continuous : Continuous (restrict (K:=ℂ) h) := continuous_pi fun i => continuous_apply (includeIndex h i)
  have onto : Function.Surjective (restrict (K:=ℂ) h) := (includeIndex h).injective.surjective_comp_right
  have existsT := du.nonempty.preimage onto
  obtain ⟨T,hsmall,hlarge⟩ := dv.inter_open_nonempty _ (hu.preimage continuous) existsT
  rw [← rankU _ hsmall, ← rankV _ hlarge]
  exact cprank_restrict h T

end TensorDimensionRestriction
#print axioms TensorDimensionRestriction.cprank_restrict
#print axioms TensorDimensionRestriction.generic_mono
#print axioms TensorDimensionRestriction.cprank_pad
#print axioms TensorDimensionRestriction.rank_range_subset
