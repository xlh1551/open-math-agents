import IndigoRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_band (H : GingerRecord e d j h u g m q k)
    (large : 361≤e) (limit : u+5≤2*Nat.log 2 e)
    (near : (2^j-d)*2^h≤2*2^j) : LantanaBand d j (j-h) (2^j-d) (m-2) q := by
  have grow := (nerine_growth large).2
  have low := H.witness.lower
  have eight := (jade_small_mod H.witness.dv (by have := low.big;omega)).2.2
  have sp := low.split
  have sc := H.scale
  have grade := H.grade
  have dist := H.dist
  have cap := H.cap
  have lim : 2*q+1<2^(u+7) := by
    have cmp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u+7 by omega)
    rw [pow_succ] at cmp
    have := H.upper
    omega
  have side : KalmiaSide e d j h u q 1 := Or.inl ⟨rfl,low⟩
  exact (lantana_frame (r:=7) (s:=u+7) (k:=m-2) side (by omega) (wattle_ivy H.witness.path)
    eight near le_rfl (by omega) (by omega) lim le_rfl).1

theorem indigo_middle (H : LantanaBand d j a D k q)
    (lo : 5*2^k+4≤4*q) (hi : 4*q≤9*2^k) : False := by
  rcases lantana_interval H.legal H.pos H.sum H.room H.large with small|big
  · have cmp : 4*D^2≤5*(2^a)^2 := by
      nlinarith only [Nat.pow_le_pow_left small.le 2,Nat.zero_le ((2^a)^2)]
    nlinarith only [H.above,Nat.mul_le_mul_left (2^k) cmp,Nat.mul_le_mul_right ((2^a)^2) lo]
  have cmp := Nat.pow_le_pow_left big 2
  nlinarith only [H.below,Nat.mul_le_mul_left (2^k) cmp,Nat.mul_le_mul_right ((2^a)^2) hi]

#print axioms indigo_band
#print axioms indigo_middle

end FiveSeedForest
