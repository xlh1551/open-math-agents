import TensorGenericDominance

/-! # Existence of generic CP rank for every three-dimensional complex format

Apply the algebraic dichotomy to the polynomial parametrization of sums of r
simple tensors. The least r for which the closure has interior is generic.
The polynomial-image and tensor-decomposition tools are by @mattdorman,
project reduction #3300. Assembly and the closure argument by @xlh1551.
-/
namespace TensorGenericExistence
open Arxiv.«0805.3777» Set CriticalReduction

private theorem dense_interior_of_closure {I J : Type} [Finite I] [Finite J]
    (F : J → MvPolynomial I ℂ)
    (h : (interior (closure (Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j))))).Nonempty) :
    Dense (interior (Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j)))) := by
  classical
  let image := Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j))
  have hinj : Function.Injective (MvPolynomial.aeval F : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ) := by
    apply algebraicIndependent_iff_injective_aeval.mp
    apply algebraicIndependent_iff.mpr
    intro Q hQ
    by_contra hne
    have hs : image ⊆ {y : J → ℂ | MvPolynomial.eval y Q = 0} := by
      rintro _ ⟨x,rfl⟩
      change MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) Q=0
      rw [← eval_substitution F x Q, hQ, map_zero]
    have closed : IsClosed {y : J → ℂ | MvPolynomial.eval y Q = 0} := isClosed_eq (MvPolynomial.continuous_eval Q) continuous_const
    obtain ⟨y,hy⟩ := h
    have bad := interior_mono (closure_minimal hs closed) hy
    rw [interior_polynomial_zero_locus Q hne] at bad
    exact bad
  obtain ⟨P,hP,cover⟩ := Dominance.principal_open_in_image F hinj
  let Z := {y : J → ℂ | MvPolynomial.eval y P = 0}
  have ho : IsOpen Zᶜ := (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).isOpen_compl
  have hd : Dense Zᶜ := interior_eq_empty_iff_dense_compl.mp (interior_polynomial_zero_locus P hP)
  apply hd.mono
  apply interior_maximal _ ho
  intro y hy
  obtain ⟨x,hx⟩ := cover y hy
  exact ⟨x,funext hx⟩

private def index1 {n : ℕ} (q : HolorIndex [n]) : Fin n :=
  match q with
  | ⟨i::_,h⟩ => ⟨i,(List.forall₂_cons.mp h).1⟩
  | ⟨[],h⟩ => nomatch h

private theorem rank_set_polynomial (a b c r : ℕ) :
    ∃ F : HolorIndex [a,b,c] → MvPolynomial (Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) ℂ,
      {T : Holor ℂ [a,b,c] | T.cprank ≤ r} =
        Set.range (fun x => fun j => MvPolynomial.eval x (F j)) := by
  classical
  obtain ⟨E,hE⟩ := rectangular_indices a b c
  let P := Fin r × (Fin a ⊕ Fin b ⊕ Fin c)
  let F (q : HolorIndex [a,b,c]) : MvPolynomial P ℂ := ∑ t : Fin r,
    MvPolynomial.X (t,Sum.inl (E q).1) * MvPolynomial.X (t,Sum.inr (Sum.inl (E q).2.1)) *
      MvPolynomial.X (t,Sum.inr (Sum.inr (E q).2.2))
  refine ⟨F,Set.ext fun T => ⟨?_,?_⟩⟩
  · intro hT
    obtain ⟨x,y,z,h⟩ := sum_coordinates E hE T r hT
    let pack (p : P) := p.2.elim (x p.1) (Sum.elim (y p.1) (z p.1))
    exact ⟨pack,funext fun q => by simpa [F,pack] using h q⟩
  · rintro ⟨x,rfl⟩
    let va (t : Fin r) (i : HolorIndex [a]) := x (t,Sum.inl (index1 i))
    let vb (t : Fin r) (i : HolorIndex [b]) := x (t,Sum.inr (Sum.inl (index1 i)))
    let vc (t : Fin r) (i : HolorIndex [c]) := x (t,Sum.inr (Sum.inr (index1 i)))
    have eq : (fun q => MvPolynomial.eval x (F q)) =
        ∑ t : Fin r, Holor.mul (va t) (Holor.mul (vb t) (vc t)) := by
      funext q
      obtain ⟨⟨i,j,k⟩,rfl⟩ := E.symm.surjective q
      rw [Dominance.eval_holor_sum]
      simp only [F, map_sum, map_mul, MvPolynomial.eval_X, Equiv.apply_symm_apply]
      rw [hE]
      apply Finset.sum_congr rfl
      intro t _
      exact mul_assoc _ _ _
    change Holor.cprank (fun q => MvPolynomial.eval x (F q)) ≤ r
    rw [eq]
    exact Nat.find_min' _ (Dominance.tensor_sum_rank va vb vc)

theorem exists_generic (a b c : ℕ) : ∃ r, IsGenericRank [a,b,c] r := by
  classical
  let S (r : ℕ) := {T : Holor ℂ [a,b,c] | T.cprank ≤ r}
  let P (r : ℕ) := (interior (closure (S r))).Nonempty
  have large : ∃ r, P r := by
    refine ⟨[a,b,c].prod,?_⟩
    have all : S [a,b,c].prod = Set.univ := Set.eq_univ_of_forall fun T => Holor.cprank_upper_bound T
    change (interior (closure (S [a,b,c].prod))).Nonempty
    rw [all,closure_univ,interior_univ]
    exact Set.univ_nonempty
  let r := Nat.find large
  have here : P r := Nat.find_spec large
  obtain ⟨F,hF⟩ := rank_set_polynomial a b c r
  obtain ⟨E,_⟩ := rectangular_indices a b c
  let _ : Finite (HolorIndex [a,b,c]) := Finite.of_equiv _ E.symm
  have dense : Dense (interior (S r)) := by
    change Dense (interior {T : Holor ℂ [a,b,c] | T.cprank ≤ r})
    rw [hF]
    apply dense_interior_of_closure F
    rwa [← hF]
  refine ⟨r,?_⟩
  by_cases zero : r=0
  · exact ⟨interior (S r),isOpen_interior,dense,fun T h =>
      le_antisymm (interior_subset (s:=S r) h : T.cprank ≤ r) (by omega)⟩
  · have no := Nat.find_min large (m:=r-1) (by change r-1<r; omega)
    have empty : interior (closure (S (r-1)))=∅ := Set.not_nonempty_iff_eq_empty.mp no
    have dl := interior_eq_empty_iff_dense_compl.mp empty
    refine ⟨interior (S r) ∩ (closure (S (r-1)))ᶜ,
      isOpen_interior.inter isClosed_closure.isOpen_compl,
      dense.inter_of_isOpen_left dl isOpen_interior, ?_⟩
    intro T ht
    have hi : T.cprank ≤ r := interior_subset (s:=S r) ht.1
    have lo : ¬ T.cprank ≤ r-1 := fun e => ht.2 (subset_closure e)
    omega

end TensorGenericExistence
#print axioms TensorGenericExistence.exists_generic
