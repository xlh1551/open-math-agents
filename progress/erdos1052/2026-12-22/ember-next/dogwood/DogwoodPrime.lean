import DogwoodExact

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dog_ginger (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k) :
    4*padicValNat 2 (d-1)<u+g ∧ padicValNat 2 (d-1)=padicValNat 2 (q-1) ∧
    padicValNat 2 (q-1)=padicValNat 2 (e*k-2) := by
  have near := H.dist
  have cap := H.cap
  have grade := H.grade
  have sp := H.witness.lower.split
  have side : 2*bayWidth d≤e := by omega
  have eu : e-2*bayWidth d=u := by omega
  have eg : e+4-4*bayHeight d=g := by omega
  have qp := (Nat.one_le_pow _ _ (by decide : 0<2)).trans_lt H.lower
  have inv := iris_inverse H.witness.lower
  have kp : 2<e*k := by
    have big := (quill_facts bad).2.2.1
    have ek := H.ek
    have pos : 0<k := by by_contra! no;rw [show k=0 by omega,mul_zero] at ek;omega
    have le := Nat.le_mul_of_pos_right e pos
    omega
  obtain ⟨top,same⟩ := dog_coincide bad side (by omega) qp (by rw [eu];exact inv)
  refine ⟨by omega,same,dog_same qp kp (t:=(u+1)/2) (by omega) ?_⟩
  intro w hw
  exact dog_equation H.witness.eq (by omega) (by omega)

theorem dog_prime (bad : PoppyBad e d) (ep : e.Prime) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    ∃ m q k, GingerRecord e d j h u g m q k ∧
      4*padicValNat 2 (d-1)<u+g ∧ padicValNat 2 (d-1)=padicValNat 2 (q-1) ∧
      padicValNat 2 (q-1)=padicValNat 2 (e*k-2) := by
  have keep := bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨m,q,k,H⟩ := ginger_data D free ep fail
  exact ⟨m,q,k,H,dog_ginger keep H⟩

#print axioms dog_ginger
#print axioms dog_prime

end FiveSeedForest
