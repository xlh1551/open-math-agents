import LarkspurSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_cap (rp : 4≤R) (pr : p≤R) (lr : L≤R^(n+2))
    (lt : w<L*(p*(2*R^(3*n+3))+1)*p) : w<R^(4*n+8) := by
  have pos : 0<R := by omega
  have step : p*(2*R^(3*n+3))+1≤R^(3*n+5) := by
    have aux : 2*p+1≤R^2 := by nlinarith
    rw [show 3*n+5=2+(3*n+3) by omega,pow_add R 2 (3*n+3)]
    have v := Nat.mul_le_mul_right (R^(3*n+3)) aux
    have high : 1≤R^(3*n+3) := Nat.one_le_pow _ _ pos
    nlinarith only [v,high]
  apply lt.trans_le
  have b := Nat.mul_le_mul (Nat.mul_le_mul lr step) pr
  rwa [←pow_add,←pow_succ,show n+2+(3*n+5)+1=4*n+8 by omega] at b

theorem larkspur_obstruction (odd : Odd Q) (pp : p.Prime) (pq : p∣Q)
    (large : padicValNat p (2^Nat.totient Q-1)≤n+1) (rp : 4≤R) (qr : Q≤R)
    (bad : PoppyBad e d) (big : 8*p≤e) (unit : ¬(p:ℤ)∣δ) (bound : δ.natAbs≤R^(3*n+3))
    (md : ((Q^(n+1):ℕ):ℤ)*(((d-1)/2^i:ℕ):ℤ) ≡ δ [ZMOD (2:ℤ)^w]) :
    w<R^(4*n+8) := by
  obtain ⟨L,F,base,le,nof⟩ := larkspur_period odd pp pq large
  have pd : p∣Q^(n+1) := pq.trans (dvd_pow_self _ (by omega))
  exact larkspur_cap rp ((Nat.le_of_dvd odd.pos pq).trans qr)
    (le.trans (Nat.pow_le_pow_left qr _))
    (saffron_bad bad pp (tarragon_odd odd pp pq) (ulmus_small bad big)
      odd.pow base pd nof unit bound md)

#print axioms larkspur_cap
#print axioms larkspur_obstruction

end FiveSeedForest
