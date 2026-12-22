import SnowdropShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem snowdrop_windows (bad : PoppyBad e d) (legal : Ivy (d-1))
    (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (charge : ∀ m, 33^m*(S m).card≤2^23*40^m)
    (odd : Odd Q) (op : Odd P) (big : 1<Q) (cop : Q.Coprime P.natAbs)
    (xv : X.natAbs=2^v) (ax : α*2^w= -(P*X))
    (rp : 16≤R) (qr : 4*Q<R) (pr : P.natAbs≤R)
    (ha : α.natAbs≤R^2) (hb : (β*Q).natAbs≤R^4) (hc : (P^2*2^t).natAbs≤R^4)
    (eq : P*q=(Q:ℤ)+α*2^w+β*(2^w)^2)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^j])
    (inv : (Q:ℤ)*d ≡ P [ZMOD 2^w]) (rt : R<2^a) (time : w=s/2)
    (room : 2*Q*w≤j) : 33^a*s≤(484*2^23)*40^a := by
  let m := Nat.log 2 Q+1
  have ma : m≤a := (Nat.log_lt_of_lt_pow odd.pos.ne' (show Q<2^a by omega))
  have qm : Q<2^m := Nat.lt_pow_succ_log_self (by decide) _
  by_cases enough : a+(S m).card+m≤w
  · obtain ⟨l,lp,base,lq,ls⟩ := primrose_initial odd big (quill_facts bad).1.pos cop inv
      (pr.trans_lt rt) qm.le (words m) enough
    have fit := (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 lq)).trans room
    have units := senna_units odd cop xv ax t
    obtain ⟨n,D,G,T,ξ,_,_,div,sq,_,H,co,sz,md⟩ := senna_expansion odd op big units
      (by omega : 4≤R) (by omega) pr ha hb hc eq main lp base lq fit rt
    have win := silene_limit bad legal H (div.trans sq) co md sz
    have ar : a=m+(a-m) := by omega
    exact snowdrop_long ls ar (senna_room lp time (senna_scale big lp sq rfl ar) win) charge
  exact snowdrop_short ma time (lt_of_not_ge enough) charge

#print axioms snowdrop_windows

end FiveSeedForest
