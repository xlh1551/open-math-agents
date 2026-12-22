import GladiolusPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glad_position (H : LantanaBand d j a D k q)
    (v3 : v%4=3) (room : v+1≤a)
    (lo : 2^(v-2)*(D-2^a)<2^a) (hi : 2^a<2^(v+1)*(D-2^a)) : False := by
  have low := H.low
  have parent : ∀ i, v-1 ≤ i → i≤v+1 →
      2^i*(D-2^a)<2^a ∨ 2*2^a≤2^i*(D-2^a) := by
    intro i le ge
    by_contra! cmp
    rw [Nat.mul_sub] at cmp
    have := lantana_parent H.legal H.pos H.sum H.room
      (by omega : 1 ≤ i) (by omega) (by omega) (by omega)
    omega
  have a1 := parent (v-1) le_rfl (by omega)
  have a2 := parent v (by omega) (by omega)
  have a3 := parent (v+1) (by omega) le_rfl
  have p1 : 2^(v-1)=2^(v-2)*2 := by rw [←pow_succ,show v-2+1=v-1 by omega]
  have p2 : 2^v=2^(v-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have step : ∀ i, 2^(i+1)*(D-2^a)=2*(2^i*(D-2^a)) := by
    intro i;rw [pow_succ',mul_assoc]
  have step1 : 2^(v-1)*(D-2^a)=2*(2^(v-2)*(D-2^a)) := by rw [p1];ring
  have step2 : 2^v*(D-2^a)=2*(2^(v-1)*(D-2^a)) := by rw [p2];ring
  have step3 := step v
  omega

theorem glad_ratio (_xp : 0<X) (lo : X≤D) (hi : D<2*X)
    (small : a<2^l) (big : 2^l≤2*a) (base : B=2^l*V)
    (below : B*D^2<(B+2+a)*X^2)
    (above : (B+2+a)*X^2<B*D^2+X^2) :
    V*(D-X)<X ∧ X<8*V*(D-X) := by
  obtain ⟨Y,hy⟩ := Nat.exists_eq_add_of_le lo
  rw [hy,Nat.add_sub_cancel_left]
  rw [hy,base] at below above
  rw [hy] at hi
  constructor
  · by_contra! no
    have prod := Nat.mul_le_mul_left (2^l*X) no
    have cap := Nat.mul_le_mul_right (X^2) (show 2+a≤2*2^l by omega)
    nlinarith only [below,prod,cap,Nat.zero_le (2^l*V*Y^2)]
  · by_contra! no
    have prod := Nat.mul_le_mul_left (2^l*X) no
    have cap := Nat.mul_le_mul_right (X^2) big
    have yd := Nat.mul_le_mul_left (2^l*V*Y) (show Y≤X by omega)
    nlinarith only [above,prod,cap,yd,Nat.zero_le (2^l*V*X*Y),Nat.zero_le (X^2)]

#print axioms glad_position
#print axioms glad_ratio

end FiveSeedForest
