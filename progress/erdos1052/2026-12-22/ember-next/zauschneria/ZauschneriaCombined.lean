import YpsilandraPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem za_compare {n L H T : ℤ} (np : 0<n) (hp : 0<H) (tp : 0<T)
    (form : L=2*n+1) (small : T<H^3) :
    0<12*yp_diff n L H T ∧ 12*yp_diff n L H T<8192*n^3*H^3 := by
  have pl : 0<L := by omega
  have fit : L≤3*n := by omega
  have lo : 2*n*(7*n)*(6*n)≤L*(4*L-n)*(4*L-2*n) := by
    have ll : 2*n≤L := by omega
    have ml : 7*n≤4*L-n := by omega
    have rl : 6*n≤4*L-2*n := by omega
    have mp : 0≤4*L-n := by omega
    have rp : 0≤4*L-2*n := by omega
    gcongr
  have hi : L*(4*L-n)*(4*L-2*n)≤3*n*(11*n)*(10*n) := by
    have ml : 4*L-n≤11*n := by omega
    have rl : 4*L-2*n≤10*n := by omega
    have mp : 0≤4*L-n := by omega
    have rp : 0≤4*L-2*n := by omega
    gcongr
  have right : 3*n*L*(3*L-n)≤3*n*(3*n)*(8*n) := by
    have aux : 3*L-n≤8*n := by omega
    have mp : 0≤3*L-n := by omega
    gcongr
  have step : H^2≤H^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℤ)≤H by omega) (sq_nonneg H)]
  have hle : H≤H^3 := by nlinarith
  have prod : 0<n^3*H^3 := by positivity
  have bound : 6*n^2*L*H≤6*n^2*(3*n)*H^3 := by gcongr
  have small' : 6*n^3*(T-1)≤6*n^3*H^3 := by
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have pos : 0≤6*n^3*(T-1)+6*n^2*L*H := by
    have : 0≤T-1 := by omega
    positivity
  have non : 0≤3*n*L*(3*L-n)*H^2 := by
    have : 0≤3*L-n := by omega
    positivity
  unfold yp_diff
  constructor
  · nlinarith only [pos,prod,mul_le_mul_of_nonneg_right lo (by positivity : 0≤H^3),
      mul_le_mul_of_nonneg_right right (sq_nonneg H),
      mul_le_mul_of_nonneg_left step (by positivity : 0≤n^3)]
  nlinarith only [small',bound,non,prod,mul_le_mul_of_nonneg_right hi (by positivity : 0≤H^3)]

theorem za_bound (ns : N≤2^B) (fit : 7*B+13≤m) :
    8192*N^3*(2^m)^3≤(2^(m-B))^4 := by
  calc
    _ ≤ 8192*(2^B)^3*(2^m)^3 := by gcongr
    _ = 2^(13+B*3+m*3) := by
      rw [pow_add,pow_add,pow_mul 2 B,pow_mul 2 m]
      rfl
    _ ≤ _ := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem za_exclude (R : TrBad e d u g k q N w r m A C a b T l s) : False := by
  let B := s/2
  let P := 2^(m-B)
  let H := 2^m
  let L := 2*N+1
  obtain ⟨np,nb,fit,_⟩ := xy_size R (show B=s/2 from rfl)
  obtain ⟨px,ph,rev,val⟩ := xy_precision R (show B=s/2 from rfl) (show P=2^(m-B) from rfl)
  have dp := R.sweet.lower.big
  let x := (d:ℤ)-1
  have dx : 1+x=(d:ℤ) := by unfold x;ring
  have xp : (P:ℤ)∣x := by
    unfold x
    have aux : (P:ℤ)∣((d-1:ℕ):ℤ) := by exact_mod_cast px
    rw [Nat.cast_sub dp.le,Nat.cast_one] at aux
    exact aux
  have hp : (P:ℤ)∣(H:ℤ) := by exact_mod_cast ph
  have eq : (1+x)^N+(H:ℤ)*T ≡ 1 [ZMOD (P:ℤ)^4] := by
    rw [dx]
    have aux : d^N+H*T ≡ 1 [MOD P^4] := rev
    simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_mul,Nat.cast_add] using
      Int.natCast_modEq_iff.mpr aux
  have tv : (T:ℤ) ≡ (1+x)^L [ZMOD (P:ℤ)^4] := by
    rw [dx]
    have aux : T ≡ d^L [MOD P^4] := val
    simpa only [Nat.cast_pow] using Int.natCast_modEq_iff.mpr aux
  have out := Int.modEq_zero_iff_dvd.mp (yp_reduce xp hp eq tv)
  have tp := R.term.raw.tp
  have small : T<H^3 := by
    unfold H
    rw [←pow_mul,mul_comm m]
    exact (wt_upper R).2.2
  have hp' : 0<H := by unfold H;positivity
  obtain ⟨lo,hi⟩ := za_compare (n:=N) (H:=H) (L:=L) (T:=T)
    (by exact_mod_cast np) (by exact_mod_cast hp') (by exact_mod_cast tp)
    (by unfold L;push_cast;rfl) (by exact_mod_cast small)
  have bound : 8192*(N:ℤ)^3*(H:ℤ)^3≤(P:ℤ)^4 := by
    have aux : 8192*N^3*H^3≤P^4 := za_bound nb fit
    exact_mod_cast aux
  exact (hi.trans_le bound).not_ge (Int.le_of_dvd lo out)

theorem za_combined {P Q : ℕ} (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (large : 2*g<u) (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1)) :
    2*u^2+4*u*padicValNat 2 (d-1)+12*u*r<(3*e+u)*g := by
  by_contra! fail
  obtain ⟨_,_,_,_,_,_,_,_,R⟩ := tr_witness bad H large weight qp saving rfl rfl fail
  exact za_exclude R

#print axioms za_compare
#print axioms za_bound
#print axioms za_exclude
#print axioms za_combined

end FiveSeedForest
