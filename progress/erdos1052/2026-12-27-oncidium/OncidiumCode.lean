import OncidiumPrior

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {T U d e : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem onc_gap (bad : PoppyBad e d) :
    e+4-4*bayHeight d+12≤Nat.log 2 e := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left (Nat.not_le_of_gt fail)
  omega

abbrev OncCode := ℕ × ℕ × ℕ × ℕ × ℕ

def OncFor (a : ℕ × ℕ) (T : ℕ) (c : OncCode) : Prop :=
  ∃ h u q x : ℕ, PoppyRecord a.1 a.2 c.2.1
    (T+2*c.2.2.2.1-2*c.2.2.1-c.1) c.2.2.2.1 c.2.2.2.2 h u q x

-- Store the parity of the unused log range and half of it in the outer index.
theorem onc_assign (bad : PoppyBad e d) (st : Nat.log 2 e≤T)
    (win : elmDistance e (2*bayWidth d)≤U) :
    ∃ c∈range 2 ×ˢ (range 2 ×ˢ oncPrior_quillBuckets ((T+U-12)/2)), OncFor (e,d) T c := by
  have gap := onc_gap bad
  obtain ⟨b,m,z,u,q,x,hb,hz,scale,H⟩ := oncPrior_quill_data bad
  unfold poppyWidth at scale
  let l := m+(T-Nat.log 2 e)/2
  let i := (T-Nat.log 2 e)%2
  have hi : i<2 := Nat.mod_lt _ (by decide)
  have ml : m≤l := by unfold l;omega
  have lt : l≤(T+U-12)/2 := by unfold l;omega
  have first := oncPrior_poppy_member oncPrior_quillSamples ml hz
  have second := oncPrior_poppy_member (oncPrior_poppyBlocks oncPrior_quillSamples) lt first
  refine ⟨(i,b,l,m,z),mem_product.mpr ⟨mem_range.mpr hi,
    mem_product.mpr ⟨mem_range.mpr hb,second⟩⟩,bayHeight d,u,q,x,?_⟩
  dsimp only
  rw [show T+2*m-2*l-i=Nat.log 2 e by unfold l i;omega]
  exact H

theorem onc_injective {a f : ℕ × ℕ} {c : OncCode}
    (one : OncFor a T c) (two : OncFor f T c) : a=f := by
  obtain ⟨_,_,_,_,H⟩ := one
  obtain ⟨_,_,_,_,J⟩ := two
  obtain ⟨left,right⟩ := oncPrior_poppy_unique H J
  exact Prod.ext left right

theorem onc_pair_count (X : Finset (ℕ × ℕ)) (bad : ∀a∈X, PoppyBad a.1 a.2)
    (st : ∀a∈X, Nat.log 2 a.1≤T)
    (win : ∀a∈X, elmDistance a.1 (2*bayWidth a.2)≤U) :
    33^((T+U-12)/2)*X.card≤2^31*40^((T+U-12)/2) := by
  let L := (T+U-12)/2
  let S := range 2 ×ˢ (range 2 ×ˢ oncPrior_quillBuckets L)
  have aux : ∀a : ℕ × ℕ, ∃ c : OncCode, a∈X → c∈S ∧ OncFor a T c := by
    intro a
    by_cases ha : a∈X
    · obtain ⟨c,hc,h⟩ := onc_assign (bad a ha) (st a ha) (win a ha)
      exact ⟨c,fun _ => ⟨hc,h⟩⟩
    exact ⟨(0,0,0,0,0),fun h => (ha h).elim⟩
  choose f hf using aux
  have bound : X.card≤S.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      exact (hf a ha).1
    intro a ha b hb eq
    have h := (hf a ha).2
    rw [eq] at h
    exact onc_injective h (hf b hb).2
  apply (Nat.mul_le_mul_left _ bound).trans
  unfold S
  rw [card_product,card_product,card_range,←mul_assoc 2 2,mul_left_comm]
  apply (Nat.mul_le_mul_left (2*2) (oncPrior_quill_words L)).trans
  rw [←mul_assoc]
  exact le_rfl

#print axioms onc_gap
#print axioms onc_assign
#print axioms onc_injective
#print axioms onc_pair_count

end FiveSeedForest
