import Erdos142ProductBounds
import Mathlib.Data.Nat.Log
namespace Erdos142DigitProduct
open OAI.Erdos3 Erdos142ExtremalBridge

theorem fiber_bound {k M N q L : ℕ} (hk : 2≤k) (hM : 1≤M) (gap : 2*M≤q+1)
    (B : Finset ℕ) (A : ℕ → Finset ℕ) (hB : B ⊆ Finset.Icc 1 N)
    (hA : ∀ j∈B, A j ⊆ Finset.Icc 1 M) (freeB : APFree (B : Set ℕ) k)
    (freeA : ∀ j∈B, APFree (A j : Set ℕ) k)
    (fit : ∀ j∈B, ∀ x∈A j, encode q (x,j) ≤ L) :
    (∑ j ∈ B, (A j).card) ≤ extremalNumber k L := by
  classical
  let layer (j : ℕ) := (A j).image fun x => (x,j)
  let F := B.biUnion layer
  have mem {v : ℕ × ℕ} : v ∈ F ↔ v.2 ∈ B ∧ v.1∈A v.2 := by
    rcases v with ⟨x,j⟩
    simp [F,layer]
  have dis : (B : Set ℕ).PairwiseDisjoint layer := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro pt hi hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,_,e⟩ := Finset.mem_image.mp hj
    exact ne (congrArg Prod.snd e).symm
  have card : F.card = ∑ j ∈ B, (A j).card := by
    rw [Finset.card_biUnion dis]
    exact Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have bounded (v : ℕ × ℕ) (hv : v∈F) : v.1∈Finset.Icc 1 M ∧ v.2∈B :=
    ⟨hA _ (mem.mp hv).1 (mem.mp hv).2,(mem.mp hv).1⟩
  have free := fiber_free hk bounded hB gap (fun j => by
    rintro ⟨a,d,hd,inside⟩
    have fromPair (i : ℕ) (hi : i<k) := mem.mp (inside i hi : (a+i*d,j)∈F)
    exact freeA j (fromPair 0 (by omega)).1 ⟨a,d,hd,fun i hi => (fromPair i hi).2⟩) freeB
  have inc : F.image (encode q) ⊆ Finset.Icc 1 L := by
    intro z hz
    obtain ⟨⟨x,j⟩,mem',rfl⟩ := Finset.mem_image.mp hz
    have hj := mem.mp mem'
    have pos := (Finset.mem_Icc.mp (bounded _ mem').1).1
    exact Finset.mem_Icc.mpr ⟨by unfold encode; omega,fit j hj.1 x hj.2⟩
  have mono : F ⊆ (Finset.Icc 1 M) ×ˢ B := fun v h => Finset.mem_product.mpr (bounded v h)
  have inject := (injective_digits (A:=Finset.Icc 1 M) (fun _ h => h) hB (by omega : M≤q)).mono mono
  rw [← card,← Finset.card_image_of_injOn inject]
  exact card_le_extremal inc free

private theorem ext_mono {k m n : ℕ} (hk : 2≤k) (h : m≤n) : extremalNumber k m ≤ extremalNumber k n := by
  obtain ⟨A,ha,free,card⟩ := attained k m hk
  rw [← card]
  exact card_le_extremal (fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (ha hx)).1,
    (Finset.mem_Icc.mp (ha hx)).2.trans h⟩) free

theorem partial_last_digit (k M N L : ℕ) (hk : 2≤k) (hL : 1≤L) (hLM : L≤M) (hN : 1≤N) :
    (Set.IsAPOfLengthFree.maxCard k N-1)*Set.IsAPOfLengthFree.maxCard k M+
      Set.IsAPOfLengthFree.maxCard k L ≤ Set.IsAPOfLengthFree.maxCard k (L+(2*M-1)*(N-1)) := by
  classical
  simp only [maxCard_eq k _ hk]
  let q := 2*M-1
  obtain ⟨A,ha,fa,ea⟩ := attained k M hk
  obtain ⟨B,hb,fb,eb⟩ := attained k N hk
  obtain ⟨D,hd,fd,ed⟩ := attained k L hk
  let f (j : ℕ) := if j=N then D else A
  have bound := fiber_bound (q:=q) (L:=L+q*(N-1)) hk (by omega : 1≤M) (by dsimp [q]; omega)
    B f hb (fun j _ x hx => by
      by_cases e : j=N
      · simp [f,e] at hx
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hd hx)).1,(Finset.mem_Icc.mp (hd hx)).2.trans hLM⟩
      · exact ha (by simpa [f,e] using hx)) fb
    (fun j _ => by
      by_cases e : j=N
      · simpa [f,e] using fd
      · simpa [f,e] using fa)
    (fun j hj x hx => by
      by_cases e : j=N
      · subst j
        exact Nat.add_le_add_right (Finset.mem_Icc.mp (hd (by simpa [f] using hx))).2 _
      · have lo := Finset.mem_Icc.mp (hb hj)
        have ord := Nat.mul_le_mul_left q (show j-1+1≤N-1 by omega)
        rw [Nat.mul_add,Nat.mul_one] at ord
        have small := (Finset.mem_Icc.mp (ha (by simpa [f,e] using hx))).2
        have : M≤q := by dsimp [q]; omega
        change x+q*(j-1)≤L+q*(N-1)
        omega)
  by_cases top : N∈B
  · rw [← Finset.sum_erase_add _ _ top] at bound
    have rest : (∑ j ∈ B.erase N, (f j).card)=(B.card-1)*A.card := by
      trans ∑ _j ∈ B.erase N, A.card
      · exact Finset.sum_congr rfl fun j hj => by simp [f,(Finset.mem_erase.mp hj).1]
      · simp [Finset.card_erase_of_mem top]
    simpa [rest,f,ea,eb,ed,q] using bound
  · have same : (∑ j ∈ B, (f j).card)=B.card*A.card := by
      trans ∑ _j ∈ B, A.card
      · exact Finset.sum_congr rfl fun j hj => by
          have ne : j≠N := fun h => top (h ▸ hj)
          simp [f,ne]
      · simp
    rw [same,eb,ea] at bound
    have positive : 1≤extremalNumber k N := by
      apply le_trans _ (card_le_extremal (S:={1}) (N:=N) (k:=k) (by simpa using hN) ?_)
      · decide
      · rintro ⟨a,d,dpos,h⟩
        have h0 := h 0 (by omega)
        have h1 := h 1 (by omega)
        simp at h0 h1
        omega
    have split : extremalNumber k N*extremalNumber k M =
        (extremalNumber k N-1)*extremalNumber k M+extremalNumber k M := by
      conv_lhs => rw [show extremalNumber k N=extremalNumber k N-1+1 by omega]
      rw [Nat.add_mul,Nat.one_mul]
    rw [split] at bound
    exact (Nat.add_le_add_left (ext_mono hk hLM) _).trans bound

theorem finite_seed_at_size (k M N : ℕ) (hk : 2≤k) (hM : 2≤M) (hN : 1≤N) :
    Set.IsAPOfLengthFree.maxCard k M ^ Nat.log (2*M-1) (2*N-1) ≤ Set.IsAPOfLengthFree.maxCard k N := by
  let t := Nat.log (2*M-1) (2*N-1)
  have power := Nat.pow_log_le_self (2*M-1) (show 2*N-1≠0 by omega)
  have fit : ((2*M-1)^t+1)/2 ≤ N := by dsimp [t]; omega
  exact (iterated_product k M t hk (by omega)).trans (by simpa only [maxCard_eq k _ hk] using ext_mono hk fit)
end Erdos142DigitProduct
#print axioms Erdos142DigitProduct.fiber_bound
#print axioms Erdos142DigitProduct.partial_last_digit
#print axioms Erdos142DigitProduct.finite_seed_at_size
