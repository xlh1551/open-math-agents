import LarkspurLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_sharp (odd : Odd Q) (pp : p.Prime) (pq : p∣Q)
    (rp : 16≤R) (qr : 4*Q<R) :
    R^padicValNat p (2^Nat.totient Q-1) ≤ 2^(2*R-1) := by
  have qp := Nat.totient_pos.mpr odd.pos
  have op := pp.odd_of_ne_two (tarragon_odd odd pp pq)
  have := Nat.le_of_dvd odd.pos pq
  have := Nat.totient_le Q
  obtain ⟨aux,le⟩ := larkspur_logpow pp qp rp (by omega : 4*Nat.totient Q<R)
  apply (Nat.pow_le_pow_right (by omega : 0<R) (larkspur_lift odd pp pq)).trans
  rw [pow_add R]
  apply (Nat.mul_le_mul (larkspur_qpower pp op R) aux).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem larkspur_limit (odd : Odd Q) (pp : p.Prime) (pq : p∣Q)
    (rp : 16≤R) (qr : 4*Q<R) (time : w=s/2)
    (bound : w<R^(8*padicValNat p (2^Nat.totient Q-1))) : s<2^(16*R) := by
  have aux := Nat.pow_le_pow_left (larkspur_sharp odd pp pq rp qr) 8
  rw [←pow_mul,←pow_mul,mul_comm _ 8] at aux
  have le := aux.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega :
    (2*R-1)*8≤16*R-1))
  have h : (2:ℕ)^(16*R)=2^(16*R-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  omega

theorem larkspur_quadratic (odd : Odd Q) (op : Odd P) (pp : p.Prime) (pq : p∣Q)
    (pn : ¬(p:ℤ)∣P) (rp : 16≤R) (qr : 4*Q<R) (pr : P.natAbs≤R)
    (bad : PoppyBad e d) (big : 8*Q≤e)
    (ha : α.natAbs≤R^2) (hb : (β*Q).natAbs≤R^4) (hc : (P^2*2^t).natAbs≤R^4)
    (eq : P*q=(Q:ℤ)+α*2^w+β*(2^w)^2)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^bayWidth d])
    (time : w=s/2) (room : (2*Q)*w≤bayWidth d) : s<2^(16*R) := by
  have := (larkspur_valuation odd pp pq).2
  exact larkspur_limit odd pp pq rp qr time
    (larkspur_bound odd op pp pq pn (by omega : 4≤R) (by omega) pr bad big ha hb hc eq main
      ((Nat.mul_le_mul_right w (by omega)).trans room))

#print axioms larkspur_sharp
#print axioms larkspur_limit
#print axioms larkspur_quadratic

end FiveSeedForest
