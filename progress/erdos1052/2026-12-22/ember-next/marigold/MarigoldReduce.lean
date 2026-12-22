import MarigoldShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X Y α β c : ℤ}

theorem marigold_reduce (odd : Odd Q) (op : Odd P) (pp : p.Prime) (pq : p∣Q)
    (pd : (p:ℤ)∣P) (inv : P*X ≡ Q [ZMOD 2^s]) :
    ∃ (Q' : ℕ) (P' : ℤ), Q'<Q ∧ P'.natAbs≤P.natAbs ∧ Odd Q' ∧ Odd P' ∧
      P'*X ≡ Q' [ZMOD 2^s] := by
  have nz := odd.pos
  have po := pp.odd_of_ne_two (tarragon_odd odd pp pq)
  have cop : IsCoprime (2:ℤ) (p:ℤ) := by
    obtain ⟨a,ha⟩ := po
    exact ⟨-(a:ℤ),1,by rw [ha];push_cast;ring⟩
  obtain ⟨Y,eq⟩ := pd
  obtain ⟨b,eb⟩ := pq
  subst Q P
  have bp : 0<b := Nat.pos_of_mul_pos_left nz
  have gt := Nat.mul_lt_mul_of_pos_right pp.one_lt bp
  refine ⟨b,Y,by omega,?_,(Nat.odd_mul.mp odd).2,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ pp.pos
  · apply Int.odd_iff.mpr
    have h := Int.odd_iff.mp op
    have hi : (p:ℤ)%2=1 := by have := Nat.odd_iff.mp po;omega
    rw [Int.mul_emod,hi,one_mul,Int.emod_emod] at h
    exact h
  apply Int.modEq_iff_dvd.mpr
  apply cop.pow_left.dvd_of_dvd_mul_right
  have hit := Int.modEq_iff_dvd.mp inv
  rw [Int.natCast_mul] at hit
  rwa [show ((b:ℤ)-Y*X)*p=(p:ℤ)*b-p*Y*X by ring]

#print axioms marigold_reduce

end FiveSeedForest
