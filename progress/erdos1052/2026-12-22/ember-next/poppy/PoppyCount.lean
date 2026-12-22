import PoppyData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

abbrev PoppyCode := ℕ × ℕ × ℕ × ℕ

def PoppyFor (a : ℕ × ℕ) (t : ℕ) (c : PoppyCode) : Prop :=
  ∃ h u q x : ℕ, PoppyRecord a.1 a.2 c.1 (t+c.2.2.1-c.2.1) c.2.2.1 c.2.2.2 h u q x

theorem poppy_assign (bad : PoppyBad e d) (st : Nat.log 2 e≤t)
    (win : poppyWidth e d≤2*(Nat.log 2 e+A)) :
    ∃ c∈range 2 ×ˢ poppyWords (t+A), PoppyFor (e,d) t c := by
  obtain ⟨b,m,z,u,q,x,hb,hz,scale,H⟩ := poppy_data bad
  let l := m+(t-Nat.log 2 e)
  have ml : m≤l := by unfold l;omega
  have lt : l≤t+A := by unfold l;omega
  have first := poppy_member poppySamples ml hz
  have second := poppy_member (poppyBlocks poppySamples) lt first
  refine ⟨(b,l,m,z),mem_product.mpr ⟨mem_range.mpr hb,second⟩,bayHeight d,u,q,x,?_⟩
  dsimp only
  rw [show t+m-l=Nat.log 2 e by unfold l;omega]
  exact H

theorem poppy_injective {a f : ℕ × ℕ} {c : PoppyCode}
    (one : PoppyFor a t c) (two : PoppyFor f t c) : a=f := by
  obtain ⟨_,_,_,_,H⟩ := one
  obtain ⟨_,_,_,_,J⟩ := two
  obtain ⟨left,right⟩ := poppy_unique H J
  exact Prod.ext left right

theorem poppy_count (T : Finset (ℕ × ℕ)) (bad : ∀a∈T,PoppyBad a.1 a.2)
    (st : ∀a∈T,Nat.log 2 a.1≤t)
    (win : ∀a∈T,poppyWidth a.1 a.2≤2*(Nat.log 2 a.1+A)) :
    13^(t+A)*T.card≤2^29*16^(t+A) := by
  let S := range 2 ×ˢ poppyWords (t+A)
  have aux : ∀a : ℕ × ℕ, ∃ c : PoppyCode, a∈T → c∈S ∧ PoppyFor a t c := by
    intro a
    by_cases ha : a∈T
    · obtain ⟨c,hc,h⟩ := poppy_assign (bad a ha) (st a ha) (win a ha)
      exact ⟨c,fun _ => ⟨hc,h⟩⟩
    exact ⟨(0,0,0,0),fun h => (ha h).elim⟩
  choose f hf using aux
  have bound : T.card≤S.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      exact (hf a ha).1
    intro a ha b hb eq
    have h := (hf a ha).2
    rw [eq] at h
    exact poppy_injective h (hf b hb).2
  apply (Nat.mul_le_mul_left _ bound).trans
  unfold S
  rw [card_product,card_range,mul_left_comm]
  apply (Nat.mul_le_mul_left 2 (poppy_words (t+A))).trans
  rw [←mul_assoc]
  exact le_rfl

#print axioms poppy_assign
#print axioms poppy_injective
#print axioms poppy_count

end FiveSeedForest
