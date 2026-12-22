import YellowwoodLarge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_witness (bad : YlangBad e (2*w)) :
    ∃d, PoppyBad e d ∧ poppyWidth e d≤2*(Nat.log 2 e+w) := by
  obtain ⟨ep,d,fail,le⟩ := bad
  refine ⟨d,fail,?_⟩
  obtain ⟨n,S,data,free,rfl,hf⟩ := fail
  have low := ((xenon_witness data free ep).resolve_left (Nat.not_le.mpr hf)).1
  have := (quill_facts (show PoppyBad (padicValNat 2 n) d from
    ⟨n,S,data,free,rfl,hf⟩)).2.2.2.2.1
  unfold poppyWidth elmDistance
  omega

theorem yellow_small (T : Finset ℕ) (pos : 0<D)
    (bad : ∀i∈T,YlangBad (E+D*i) (2*w)) (early : ∀i∈T,Nat.log 2 (E+D*i)≤t) :
    33^(t+w)*T.card≤2^30*40^(t+w) := by
  have aux : ∀i,∃d, i∈T → PoppyBad (E+D*i) d ∧
      poppyWidth (E+D*i) d≤2*(Nat.log 2 (E+D*i)+w) := by
    intro i
    by_cases hi : i∈T
    · obtain ⟨d,hit⟩ := yellow_witness (bad i hi)
      exact ⟨d,fun _ => hit⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose d hd using aux
  let f := fun i => (E+D*i,d i)
  have inj : Function.Injective f := by
    intro i j eq
    have same : E+D*i=E+D*j := congrArg Prod.fst eq
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel same)
  rw [←Finset.card_image_of_injective T inj]
  apply quill_pair_count
  · intro pair hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (hd i hi).1
  · intro pair hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact early i hi
  · intro pair hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (hd i hi).2

#print axioms yellow_witness
#print axioms yellow_small

end FiveSeedForest
