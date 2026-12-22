import KalmiaPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kalmia_window (small : 16*q^2<2^u*e) (fac : e=p*r)
    (window : 2^(u+r)≤7*p) (ur : 1≤u) (rr : 7≤r) (cap : C≤2^u) :
    q+2^(r/2+(u+3)/2)<8*p ∧ 1+2^u+2^r*C+2^(r/2+(u+3)/2)<8*p := by
  have step : 2^u*r≤7*p := by
    rw [pow_add] at window
    exact (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=r)).le).trans window
  have qp : q<p := by
    rw [fac,mul_left_comm] at small
    have := Nat.mul_le_mul_left p step
    by_contra! le
    nlinarith only [small,this,Nat.pow_le_pow_left le 2,Nat.zero_le (p^2)]
  have one : 256≤2^(u+r) :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 8≤u+r by omega)
  have two : 128*2^u≤2^(u+r) := by
    rw [show (128:ℕ)=2^7 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have mid : 8*2^(r/2+(u+3)/2)≤2^(u+r) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have top : 2^r*C≤2^(u+r) := by
    rw [add_comm,pow_add]; exact Nat.mul_le_mul_left _ cap
  omega

theorem kalmia_crt (op : Odd p) (hp : x ≡ y [MOD p]) (he : x ≡ y [MOD 8])
    (hx : x<8*p) (hy : y<8*p) : x=y := by
  have cop : Nat.Coprime 8 p := (Nat.coprime_two_left.mpr op).pow_left 3
  exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨he,hp⟩).eq_of_lt_of_lt hx hy

theorem kalmia_mod8 (rr : 7≤r) (eight : q ≡ 1+2^u [MOD 8]) :
    2^(r/2+(u+3)/2)+q ≡ 1+2^u+2^r*C [MOD 8] ∧
    q ≡ 1+2^u+2^r*C+2^(r/2+(u+3)/2) [MOD 8] := by
  have pw (k : ℕ) (le : 3≤k) : 2^k ≡ 0 [MOD 8] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 le)
  have z := pw (r/2+(u+3)/2) (by omega)
  have w := (pw r (by omega)).mul_right C
  rw [zero_mul] at w
  have right := w.add_left (1+2^u)
  rw [add_zero] at right
  have base := eight.trans right.symm
  exact ⟨by simpa using (z.add base),by simpa using (base.add z.symm)⟩

#print axioms kalmia_window
#print axioms kalmia_crt
#print axioms kalmia_mod8

end FiveSeedForest
