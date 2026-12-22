import LarkspurValuation

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_bound (odd : Odd Q) (op : Odd P) (pp : p.Prime) (pq : p∣Q)
    (pn : ¬(p:ℤ)∣P) (rp : 4≤R) (qr : 2*Q≤R) (pr : P.natAbs≤R)
    (bad : PoppyBad e d) (big : 8*Q≤e)
    (ha : α.natAbs≤R^2) (hb : (β*Q).natAbs≤R^4) (hc : (P^2*2^t).natAbs≤R^4)
    (eq : P*q=(Q:ℤ)+α*2^w+β*(2^w)^2)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^bayWidth d])
    (room : (2*padicValNat p (2^Nat.totient Q-1)-1)*w≤bayWidth d) :
    w<R^(8*padicValNat p (2^Nat.totient Q-1)) := by
  let z := padicValNat p (2^Nat.totient Q-1)
  obtain ⟨low,high⟩ := larkspur_valuation odd pp pq
  have pd : (p:ℤ)∣Q := by exact_mod_cast pq
  obtain ⟨n,lo,hi,unit⟩ := ulmus_interval pp pd (larkspur_power odd pp pq pn t) α β (z-1)
  unfold z at lo hi
  have fit := (Nat.mul_le_mul_right w (show n+1≤2*padicValNat p (2^Nat.totient Q-1)-1
    by omega)).trans room
  have link := main.of_dvd (pow_dvd_pow (2:ℤ) fit)
  rw [mul_comm (n+1),pow_mul] at link
  obtain ⟨y,py,cap,hit⟩ := larkspur_window odd op pp pq pn (quill_facts bad).1.pos w n unit eq link
  have size := cap.trans (larkspur_delta rp (by omega) pr (by omega) ha hb hc)
  have := Nat.le_of_dvd odd.pos pq
  have bound := larkspur_obstruction (n:=n) odd pp pq (by omega) rp (by omega) bad
    (by omega) py size hit
  exact bound.trans_le (Nat.pow_le_pow_right (by omega : 0<R) (by omega))

#print axioms larkspur_bound

end FiveSeedForest
