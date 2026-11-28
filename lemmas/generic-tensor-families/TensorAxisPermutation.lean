import TensorGenericDefinition
import Mathlib.Topology.Homeomorph.Lemmas

/-! # CP rank under arbitrary permutations of the axes

The coordinate reindexing preserves pure tensors because the scalars commute.
The construction works for all finite lists of dimensions, including zero
dimensions and repeated dimensions. Credit: @xlh1551.
-/
namespace TensorAxisPermutation
open Holor Arxiv.«0805.3777» Set

private def split (n : ℕ) (ds : List ℕ) : HolorIndex (n::ds) ≃ Fin n × HolorIndex ds where
  toFun
    | ⟨i::is,h⟩ => (⟨i,(List.forall₂_cons.mp h).1⟩,⟨is,(List.forall₂_cons.mp h).2⟩)
    | ⟨[],h⟩ => nomatch h
  invFun p := ⟨p.1.val::p.2.val,.cons p.1.isLt p.2.property⟩
  left_inv := by rintro ⟨is,h⟩; cases is with | nil => cases h | cons _ _ => rfl
  right_inv := by rintro ⟨⟨i,hi⟩,⟨is,hs⟩⟩; rfl

private def liftAxis {ds es : List ℕ} (n : ℕ) (e : HolorIndex es ≃ HolorIndex ds) :=
  (split n es).trans (((Equiv.refl (Fin n)).prodCongr e).trans (split n ds).symm)

private def two (a b : ℕ) (ds : List ℕ) :=
  (split a (b::ds)).trans ((Equiv.refl (Fin a)).prodCongr (split b ds))

private def flip (A B C : Type) : A × B × C ≃ B × A × C where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapAxes (a b : ℕ) (ds : List ℕ) :=
  (two b a ds).trans ((flip (Fin b) (Fin a) (HolorIndex ds)).trans (two a b ds).symm)

variable {K : Type} [CommRing K]
private def KeepsPure {ds es : List ℕ} (e : HolorIndex es ≃ HolorIndex ds) :=
  ∀ x : Holor K ds, CPRankMax1 x → CPRankMax1 (fun q : HolorIndex es => x (e q))

private theorem lift_keeps {ds es : List ℕ} (n : ℕ) (e : HolorIndex es ≃ HolorIndex ds)
    (h : KeepsPure (K:=K) e) : KeepsPure (K:=K) (liftAxis n e) := by
  intro x hx
  cases hx with
  | cons a t ht =>
    have eq : (fun q => Holor.mul a t (liftAxis n e q)) = Holor.mul a (fun p => t (e p)) := by
      funext q
      obtain ⟨⟨i,rest⟩,rfl⟩ := (split n es).symm.surjective q
      rfl
    rw [eq]
    exact .cons _ _ (h t ht)

private theorem swap_keeps (a b : ℕ) (ds : List ℕ) : KeepsPure (K:=K) (swapAxes a b ds) := by
  intro x hx
  cases hx with
  | cons v tail htail =>
    cases htail with
    | cons w z hz =>
      have eq : (fun q => Holor.mul v (Holor.mul w z) (swapAxes a b _ q)) =
          Holor.mul w (Holor.mul v z) := by
        funext q
        obtain ⟨⟨i,j,rest⟩,rfl⟩ := (two b a _).symm.surjective q
        exact mul_left_comm _ _ _
      rw [eq]
      exact .cons _ _ (.cons _ _ hz)

private theorem pure_axes {ds es : List ℕ} (p : ds.Perm es) :
    ∃ e : HolorIndex es ≃ HolorIndex ds, KeepsPure (K:=K) e ∧ KeepsPure (K:=K) e.symm := by
  induction p with
  | nil => exact ⟨Equiv.refl _,fun _ h => h,fun _ h => h⟩
  | cons n _ ih =>
    obtain ⟨e,h,k⟩ := ih
    exact ⟨liftAxis n e, lift_keeps n e h, lift_keeps n e.symm k⟩
  | swap a b tail =>
    exact ⟨swapAxes b a tail, swap_keeps b a tail, swap_keeps a b tail⟩
  | trans _ _ ih jk =>
    obtain ⟨e,h,k⟩ := ih
    obtain ⟨g,l,m⟩ := jk
    exact ⟨g.trans e, fun x hx => l _ (h x hx), fun x hx => k _ (m x hx)⟩

private theorem map_rankMax {ds es : List ℕ} (e : HolorIndex es ≃ HolorIndex ds)
    (pres : KeepsPure (K:=K) e) {r : ℕ} (x : Holor K ds) (hx : CPRankMax r x) :
    CPRankMax r (fun q => x (e q)) := by
  -- The coordinate map preserves zero, addition, and each pure summand.
  induction hx generalizing es with
  | zero => exact .zero
  | succ n u v hu _ ih => exact .succ n _ _ (pres u hu) (ih e pres)

/-- Some coordinate reindexing induced by the list permutation preserves
the CP rank of every tensor over any commutative ring. -/
theorem cprank_reindex {ds es : List ℕ} (p : ds.Perm es) :
    ∃ e : HolorIndex es ≃ HolorIndex ds, ∀ x : Holor K ds,
      Holor.cprank (fun q => x (e q)) = x.cprank := by
  classical
  obtain ⟨e,h,k⟩ := pure_axes (K:=K) p
  refine ⟨e, fun x => ?_⟩
  have attain {ls : List ℕ} (y : Holor K ls) : CPRankMax y.cprank y :=
    Nat.find_spec (p:=fun r => CPRankMax r y) ⟨ls.prod,Holor.cprankMax_upper_bound y⟩
  apply le_antisymm
  · exact Nat.find_min' _ (map_rankMax e h x (attain x))
  · have back := map_rankMax e.symm k (fun q => x (e q)) (attain _)
    simp only [Equiv.apply_symm_apply] at back
    exact Nat.find_min' _ back

/-- All ranks actually realized agree, including the maximum. -/
theorem rank_range_eq {ds es : List ℕ} (p : ds.Perm es) :
    Set.range (fun x : Holor K ds => x.cprank) = Set.range (fun x : Holor K es => x.cprank) := by
  have inc {l₁ l₂ : List ℕ} (perm : l₁.Perm l₂) :
      Set.range (fun x : Holor K l₁ => x.cprank) ⊆ Set.range (fun x : Holor K l₂ => x.cprank) := by
    obtain ⟨e,h⟩ := cprank_reindex (K:=K) perm
    rintro _ ⟨t,rfl⟩
    exact ⟨fun q => t (e q),h t⟩
  exact Set.Subset.antisymm (inc p) (inc p.symm)

/-- Permuting the axes preserves generic rank for the topology and CP rank
used in Formal Conjectures. -/
theorem generic_of_perm {ds es : List ℕ} (p : ds.Perm es) {r : ℕ}
    (h : IsGenericRank ds r) : IsGenericRank es r := by
  obtain ⟨e,rank⟩ := cprank_reindex (K:=ℂ) p
  let H : Holor ℂ es ≃ₜ Holor ℂ ds := Homeomorph.piCongrLeft (Y:=fun _ => ℂ) e
  obtain ⟨U,hu,dU,hU⟩ := h
  refine ⟨H ⁻¹' U, hu.preimage H.continuous, dU.preimage H.isOpenMap, ?_⟩
  intro x hx
  have eq := rank (H x)
  have back : (fun q => H x (e q))=x := by
    funext q
    exact Homeomorph.piCongrLeft_apply_apply (Y:=fun _ => ℂ) e x q
  rw [back] at eq
  exact eq.trans (hU (H x) hx)

theorem generic_perm_iff {ds es : List ℕ} (p : ds.Perm es) (r : ℕ) :
    IsGenericRank ds r ↔ IsGenericRank es r :=
  ⟨generic_of_perm p,generic_of_perm p.symm⟩

end TensorAxisPermutation
#print axioms TensorAxisPermutation.cprank_reindex

#print axioms TensorAxisPermutation.generic_perm_iff

#print axioms TensorAxisPermutation.rank_range_eq
