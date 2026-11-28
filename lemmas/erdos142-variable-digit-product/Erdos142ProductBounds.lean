import Erdos142DigitProduct
namespace Erdos142DigitProduct
open OAI.Erdos3 Erdos142ExtremalBridge

theorem attained (k N : ℕ) (hk : 2≤k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ APFree (A : Set ℕ) k ∧ A.card=extremalNumber k N := by
  classical
  let F := ((Finset.Icc 1 N).powerset).filter (fun A : Finset ℕ => APFree (A : Set ℕ) k)
  have non : F.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩⟩
    rintro ⟨a,d,_,h⟩
    exact Finset.notMem_empty _ (h 0 (by omega))
  obtain ⟨A,ha,eq⟩ := F.exists_mem_eq_sup non Finset.card
  obtain ⟨inc,free⟩ := Finset.mem_filter.mp ha
  exact ⟨A,Finset.mem_powerset.mp inc,free,eq.symm⟩

theorem injective_digits {A B : Finset ℕ} {M N q : ℕ} (hA : A ⊆ Finset.Icc 1 M)
    (hB : B ⊆ Finset.Icc 1 N) (wide : M≤q) : Set.InjOn (encode q) (A ×ˢ B : Finset _) := by
  rintro ⟨x,y⟩ h ⟨u,v⟩ h' eq
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp h'
  have xx := Finset.mem_Icc.mp (hA hx)
  have uu := Finset.mem_Icc.mp (hA hu)
  have yy := Finset.mem_Icc.mp (hB hy)
  have vv := Finset.mem_Icc.mp (hB hv)
  have same : x+q*y=u+q*v := by simpa only [← shifted yy.1,← shifted vv.1] using congrArg (·+q) eq
  have eqv : y=v := by
    rcases lt_trichotomy y v with h|h|h
    · have ord := Nat.mul_le_mul_left q (show y+1≤v by omega)
      rw [Nat.mul_add,Nat.mul_one] at ord
      omega
    · exact h
    · have ord := Nat.mul_le_mul_left q (show v+1≤y by omega)
      rw [Nat.mul_add,Nat.mul_one] at ord
      omega
  subst v
  exact Prod.ext (Nat.add_right_cancel same) rfl

theorem product_bound (k M N q : ℕ) (hk : 2≤k) (hM : 1≤M) (gap : 2*M≤q+1) :
    extremalNumber k M * extremalNumber k N ≤ extremalNumber k (M+q*(N-1)) := by
  classical
  obtain ⟨A,ha,fa,ea⟩ := attained k M hk
  obtain ⟨B,hb,fb,eb⟩ := attained k N hk
  have free := product_free hk ha hb gap fa fb
  have inc : (A ×ˢ B).image (encode q) ⊆ Finset.Icc 1 (M+q*(N-1)) := by
    intro x hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ua,ub⟩ := Finset.mem_product.mp hp
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (ha ua)
    have bnd := (Finset.mem_Icc.mp (hb ub)).2
    exact Finset.mem_Icc.mpr ⟨by unfold encode; omega,
      Nat.add_le_add hi (Nat.mul_le_mul_left q (Nat.sub_le_sub_right bnd 1))⟩
  have h := card_le_extremal inc free
  rw [Finset.card_image_of_injOn (injective_digits ha hb (by omega : M≤q)),Finset.card_product,ea,eb] at h
  exact h

theorem maxCard_product (k M N : ℕ) (hk : 2≤k) (hM : 1≤M) :
    Set.IsAPOfLengthFree.maxCard k M * Set.IsAPOfLengthFree.maxCard k N ≤
    Set.IsAPOfLengthFree.maxCard k (M+(2*M-1)*(N-1)) := by
  simpa only [maxCard_eq k _ hk] using product_bound k M N (2*M-1) hk hM (by omega)

theorem iterated_product (k M t : ℕ) (hk : 2≤k) (hM : 1≤M) :
    Set.IsAPOfLengthFree.maxCard k M ^ t ≤
      Set.IsAPOfLengthFree.maxCard k (((2*M-1)^t+1)/2) := by
  let q := 2*M-1
  have hq : q+1=2*M := by dsimp [q]; omega
  have odd (u : ℕ) : q^u%2=1 := by
    induction u with
    | zero => simp
    | succ u h => rw [pow_succ,Nat.mul_mod,h,show q%2=1 by omega]
  change _ ≤ Set.IsAPOfLengthFree.maxCard k ((q^t+1)/2)
  induction t with
  | zero =>
    simp only [pow_zero]
    rw [maxCard_eq k _ hk]
    apply le_trans _ (card_le_extremal (S:={1}) (k:=k) (N:=1) (by decide) ?_)
    · decide
    · rintro ⟨a,d,hd,h⟩
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      simp at h0 h1
      omega
  | succ t ih =>
    have positive : 0<q^t := pow_pos (by omega) _
    have step : M+q*((q^t+1)/2-1)=(q^(t+1)+1)/2 := by
      let h := (q^t+1)/2-1
      have qt : q^t=2*h+1 := by dsimp [h]; have := odd t; omega
      change M+q*h=(q^(t+1)+1)/2
      rw [pow_succ,qt]
      have identical : (2*h+1)*q+1=2*(M+q*h) := by nlinarith only [hq]
      rw [identical]; omega
    rw [pow_succ,← step,Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ ih).trans (maxCard_product k M _ hk hM)
end Erdos142DigitProduct
#print axioms Erdos142DigitProduct.product_bound
#print axioms Erdos142DigitProduct.maxCard_product
#print axioms Erdos142DigitProduct.iterated_product
