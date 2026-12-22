import LarkspurMajor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_size (rp : 4≤R) (qr : Q≤R) (n a : ℕ)
    (bd : ∀ i, i≤n → (f i).natAbs≤R^(3*(a+i))) :
    ulmusSize Q n f≤(n+1)*R^(3*(a+n)) := by
  induction n generalizing a f with
  | zero => simpa only [ulmusSize,zero_add,one_mul] using bd 0 le_rfl
  | succ n ih =>
    have top : Q^(n+1)*(f 0).natAbs≤R^(3*(a+(n+1))) := by
      have h := Nat.mul_le_mul (Nat.pow_le_pow_left qr (n+1)) (bd 0 (by omega))
      rw [←pow_add] at h
      exact h.trans (Nat.pow_le_pow_right (by omega : 0<R) (by omega))
    have tail := ih (a+1) (f:=ulmusTail f) (by
      intro i hi
      unfold ulmusTail
      rw [show a+1+i=a+(i+1) by omega]
      exact bd _ (by omega))
    rw [show a+1+n=a+(n+1) by omega] at tail
    rw [ulmusSize,add_mul (n+1) 1,one_mul,add_comm (_*R^_)]
    exact Nat.add_le_add top tail

theorem larkspur_delta (rp : 4≤R) (qr : Q≤R) (pr : P.natAbs≤R) (low : n+1≤R)
    (ha : α.natAbs≤R^2) (hb : β.natAbs≤R^4) (hc : γ.natAbs≤R^4) :
    P.natAbs*ulmusSize Q n (ulmusCoeff α β γ)+Q^(n+1)≤R^(3*n+3) := by
  have pos : 0<R := by omega
  have size := larkspur_size (f:=ulmusCoeff α β γ) rp qr n 0 (by
    intro i hi
    rw [zero_add]
    exact larkspur_coefficient rp (by omega) ha hb hc)
  rw [zero_add] at size
  have l : P.natAbs*ulmusSize Q n (ulmusCoeff α β γ)≤R^(3*n+2) := by
    apply (Nat.mul_le_mul pr (size.trans (Nat.mul_le_mul_right _ low))).trans
    rw [←pow_succ',←pow_succ']
  have r := (Nat.pow_le_pow_left qr (n+1)).trans
    (Nat.pow_le_pow_right pos (by omega : n+1≤3*n+2))
  rw [pow_succ R (3*n+2)]
  have h := Nat.mul_le_mul_left (R^(3*n+2)) (by omega : 2≤R)
  omega

#print axioms larkspur_size
#print axioms larkspur_delta

end FiveSeedForest
