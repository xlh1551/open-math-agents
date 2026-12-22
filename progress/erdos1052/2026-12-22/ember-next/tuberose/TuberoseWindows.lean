import TuberoseCharge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem tuberose_windows (bad : PoppyBad e d) (legal : Ivy (d-1))
    (words : ∀ m i : ℕ, (d-1)/2^i%2^m∈S m)
    (charge : ∀ m, 33^m*(S m).card≤2^23*40^m)
    (odd : Odd Q) (op : Odd P) (cop : Q.Coprime P.natAbs)
    (ps : P.natAbs≤2^L) (big : 1<Q) (bl : b≤L)
    (hp : 10≤H) (time : s=2*w/H)
    (size : Q≤2^b) (ha : α.natAbs≤2^((L+5)*H-1)) (ht : t<H)
    (eq : P*q=(Q:ℤ)+α*2^w)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^j])
    (room : ∀ l, H*l≤w → 2*l*w≤j) (wj : w≤j) :
    33^b*s≤((13500000+18*(L-b))*2^23)*40^b := by
  let m := Nat.log 2 Q+1
  have bp : 0<b := by
    by_contra! le
    rw [show b=0 by omega,pow_zero] at size
    omega
  have od : Odd P.natAbs := Nat.odd_iff.mpr (by have := Int.odd_iff.mp op;omega)
  have p := tuberose_strict od (bp.trans_le bl) ps
  have qsmall := tuberose_strict odd bp size
  have mb : m≤b := Nat.log_lt_of_lt_pow odd.pos.ne' qsmall
  have qm : Q<2^m := Nat.lt_pow_succ_log_self (by decide) _
  by_cases small : s/2<L+(S m).card+m
  · exact tuberose_short mb bl (by omega) charge
  have pay := starwort_time time
  have le := Nat.le_mul_of_pos_left (s/2) (show 0<H by omega)
  have inv := quercus_inverse (β:=0) odd op
    (by simpa only [zero_mul,add_zero] using eq) main wj
  obtain ⟨l,lp,base,lq,ls⟩ := primrose_initial odd big (quill_facts bad).1.pos cop inv
    p qm.le (words m) (by omega)
  have fit := room l ((Nat.mul_le_mul_left H (by omega : l≤s/2)).trans pay)
  have step := tuberose_charge bad legal odd op cop p big hp time
    (qsmall.trans_le (Nat.pow_le_pow_right (by decide) bl)) ha ht eq main lp base lq fit
    (m:=m) rfl (mb.trans bl)
  exact tuberose_long ls mb bl step charge

#print axioms tuberose_windows

end FiveSeedForest
