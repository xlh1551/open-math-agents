import DelphiniumData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem delphinium_odd (H : Delphinium D Y w u z) :
    ∃ v t, 4≤v ∧ v%4=0 ∧ t%2=1 ∧ z=1+2^v*t ∧ 2*v<w := by
  have big := H.big
  have odd := H.odd
  obtain ⟨v,t,ot,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : z-1≠0)
  have val : z=1+2^v*t := by omega
  have lt : 2^v<z := by have := Nat.le_mul_of_pos_right (2^v) ot.pos;omega
  have sm := (Nat.pow_lt_pow_left lt (by decide : 2≠0)).trans_le H.small
  rw [←pow_mul,mul_comm v 2] at sm
  have vw := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp sm
  have hi := H.high
  rw [val,←add_assoc] at hi
  have vr := aconite_phase H.iy hi (Nat.odd_iff.mp ot) (by omega)
  have vp : v≠0 := by
    intro zero
    rw [zero,pow_zero,one_mul] at val
    have := Nat.odd_iff.mp ot
    omega
  exact ⟨v,t,by omega,vr,Nat.odd_iff.mp ot,val,vw⟩

#print axioms delphinium_odd

end FiveSeedForest
