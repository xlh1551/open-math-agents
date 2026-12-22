import LilacSecond

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mallow_phase (H : EustData e d f x j h u t m q)
    (oh : h%4=1) (wm : m=w+2) (iy : Ivy Y) (val : q=2^w+z)
    (sum : Y+z+2*2^w=2*2^h*2^w) : w%2=1 := by
  have yp := nerine_fifteen iy
  have hm : 2^h ≡ 2 [MOD 15] := by rw [Nat.ModEq,nerine_cycle,oh];rfl
  have aux := (hm.mul_left 2).mul_right (2^w)
  rw [←sum,Nat.ModEq] at aux
  have q3 : q%3=0 := by omega
  have phase : m%4=j%4 := by have := H.scale;have := H.oh;omega
  have ou := H.time
  have cu : 2^u ≡ 2^(u%4) [MOD 15] := nerine_cycle u

  have dm : d ≡ 1 [MOD 15] := by
    have := nerine_fifteen H.legal
    have := H.high.big
    rw [Nat.ModEq]
    omega
  have cut : 2^j-d ≡ 2^(j%4)-1 [MOD 15] := by
    apply Nat.ModEq.add_right_cancel dm
    rw [Nat.sub_add_cancel H.high.below.le,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact nerine_cycle j
  have md := (cut.pow 2).add cu
  rw [H.hu,H.high.first] at md
  have dq := dm.mul_right q
  rw [one_mul] at dq
  have qr := dq.symm.trans md
  rw [Nat.ModEq,←H.hu] at qr
  by_contra! no
  have je : j%4=0 ∨ j%4=2 := by omega
  have ue : u%4=1 ∨ u%4=3 := by omega
  rcases je with hj|hj <;> rcases ue with hu|hu <;> rw [hj,hu] at qr <;> norm_num at qr <;> omega

#print axioms mallow_phase

end FiveSeedForest
