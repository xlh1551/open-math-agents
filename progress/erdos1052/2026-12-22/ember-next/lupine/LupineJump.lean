import LupineCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem lup_jump (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (K : KnautiaData e p k b c R) (kp : 1≤k) (large : 363≤p)
    (cl : R=1 ∨ (R= -1 ∧ 3≤c ∧ 4*35^2*2^b≤(66*c)^2)) (time : u=2*t+1) :
    Nat.log 2 e+b+1≤max (2*u) (u+g)+4*k := by
  let X : ℕ := 2^(2*k)
  let V : ℕ := 2^(t+k)
  let Q : ℤ := X+2*((V:ℤ)-R)^2
  have four : 4∣X := pow_dvd_pow 2 (show 2≤2*k by omega)
  have base : 4≤X := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤2*k by omega)
  have ev : 2∣V := pow_dvd_pow 2 (show 1≤t+k by omega)
  have vp : 1≤V := by unfold V;exact (show 0<2^(t+k) by positivity)
  have link : 2^u*X=2*V^2 := by
    unfold X V
    rw [←pow_add,←pow_mul,←pow_succ',show u+2*k=(t+k)*2+1 by omega]
  have pos : 0<Q := by unfold Q X;positivity
  have hit : (X:ℤ)*q ≡ Q [ZMOD ↑(c*p)] := by
    unfold Q V X
    push_cast
    exact lup_residue bad H K time
  obtain ⟨z,hz⟩ := lup_odd K.sign ev
  have rem : ∃ z : ℤ,Q=X+4*z+2 := ⟨z,by unfold Q;rw [hz,add_assoc]⟩
  have sc := H.scale
  have mg : 4*1^2*2^b≤(2*c)^2 := by have := K.weight;rw [mul_pow];omega
  rcases lup_gap K.odd four pos rem hit with l|r
  · have le : 2*c*p≤X*q := by
      rw [mul_assoc]
      have val : (2:ℤ)*↑(c*p)≤X*q := by omega
      exact_mod_cast val
    have jump : 2*c*p≤1*2^(2*k+m) := by
      rw [one_mul,pow_add]
      exact le.trans (Nat.mul_le_mul_left X H.upper.le)
    have := imp_jump K.base (by decide : 0<1) mg jump
    omega
  have gap := H.gap
  have dn := bell_quotient H
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤m by omega)
  have qp : 2≤q := by omega
  unfold Q at r
  rcases cl with plus|⟨minus,three,margin⟩
  · rw [plus] at r
    have le := lup_plus qp vp link r
    rw [show 2^u*X=1*2^(u+2*k) by rw [pow_add,one_mul]] at le
    have := imp_jump K.base (by decide : 0<1) mg le
    omega
  rw [minus] at r
  have le := lup_minus large three base qp link r
  rw [show 2^u*X=2^(u+2*k) by rw [pow_add]] at le
  have := imp_jump K.base (by decide : 0<35) margin le
  omega

#print axioms lup_jump

end FiveSeedForest
