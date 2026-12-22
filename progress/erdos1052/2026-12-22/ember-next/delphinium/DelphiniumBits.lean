import DelphiniumRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem delphinium_bits (H : Delphinium D Y w u z) (vt : z=1+2^v*t)
    (ot : t%2=1) (many : t≠1) (vr : v%4=0) :
    ∃ L s, v<L ∧ L%4=1 ∧ 2*L<w ∧ s%2=1 ∧ z=1+2^v+2^L*s := by
  obtain ⟨k,s,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t-1≠0)
  have co := Nat.odd_iff.mp odd
  have kp : 1≤k := by
    by_contra! small
    rw [show k=0 by omega,pow_zero,one_mul] at eq
    omega
  have tv : t=1+2^k*s := by omega
  have val : z=1+2^v+2^(v+k)*s := by rw [vt,tv,pow_add];ring
  have vp : 0<2^v := by positivity
  have lt : 2^(v+k)<z := by have := Nat.le_mul_of_pos_right (2^(v+k)) odd.pos;omega
  have sm := (Nat.pow_lt_pow_left lt (by decide : 2≠0)).trans_le H.small
  rw [←pow_mul,mul_comm (v+k) 2] at sm
  have lw := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp sm
  have high := H.high
  rw [vt,←add_assoc] at high
  have aux := delphinium_complement high (by omega)
  rw [tv,←add_assoc,add_assoc (Y/2^v)] at aux
  have dv := (pow_dvd_pow 2 (show k+1≤w-v by omega)).trans aux
  have run := delphinium_run H.iy kp (v:=v) (delphinium_minus co dv)
  exact ⟨v+k,s,by omega,by omega,lw,co,val⟩

#print axioms delphinium_bits

end FiveSeedForest
