import TithoniaSpacing

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {m g p r q u H T i E F a b d k : ℕ} {z L : ℤ}

theorem tth_window (gap : r=m*p+g) (ml : 4≤m) (mm : m=4*tgtK m)
    (hh : H=2^((u+1)/2)) (ou : u%2=1) (hp : H≤p) (gp : g≤p)
    (small : 16*q^2<2^u*(p*r)) :
    -(8*(p:ℤ)*((tgtK m:ℤ)*H))≤(q:ℤ)-(1+2^u) ∧
      (q:ℤ)-(1+2^u)≤8*(p:ℤ)*((tgtK m:ℤ)*H) := by
  have bl : 1+2^u≤H^2 := by
    rw [hh,←pow_mul,show (u+1)/2*2=u+1 by omega,pow_succ]
    have : 0<(2:ℕ)^u := by positivity
    omega
  have mx : m+1≤64*m^2 := by nlinarith
  have qx := sld_small mx gap gp small (show 2^u≤H^2 by omega)
  have bound : 2*(p*(m*H))=8*p*(tgtK m*H) := by
    calc
      _ = 2*(p*((4*tgtK m)*H)) := by rw [←mm]
      _ = _ := by ring
  have bx : 1+2^u≤2*(p*(m*H)) := by
    rw [sq] at bl
    exact bl.trans ((Nat.mul_le_mul hp (Nat.le_mul_of_pos_left _ (show 0<m by omega))).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  rw [bound] at qx bx
  have top : (q:ℤ)<8*(p:ℤ)*((tgtK m:ℤ)*H) := by exact_mod_cast qx
  have base : (1:ℤ)+2^u≤8*(p:ℤ)*((tgtK m:ℤ)*H) := by exact_mod_cast bx
  have : (0:ℤ)<2^u := by positivity
  omega

theorem tth_signed (gap : r=m*p+g) (ml : 4≤m) (mm : m=4*tgtK m) (ff : tgtF m=1)
    (tt : T=2^d) (large : 2*(g+1)<T) (hh : H=2^((u+1)/2)) (ou : u%2=1)
    (hp : H≤p) (gp : g≤p) (small : 16*q^2<2^u*(p*r))
    (eq : q+E+8*p*b=1+2^u+2*1*T^2+F+8*p*a)
    (sg : (tgtK m:ℤ)*(E-F:ℤ)=2*tgtSign i (tgtK m*H*T))
    (zz : z≤ -2 ∨ 2≤z)
    (link : z^2*tgtL m g 1 H T a b i=(tgtK m:ℤ)*(1-z*H)) :
    H=T ∧ (q:ℤ)=1+2^u+8*p*(a-b:ℤ) ∧ z^2*(-(g:ℤ)*(a-b:ℤ))=(tgtK m:ℤ)*(1-z*H) := by
  let X := tgtSign i H
  let D := (T:ℤ)^2-X*T
  let n := (a-b:ℤ)
  have sign : X=H ∨ X= -(H:ℤ) := by unfold X tgtSign;split <;> simp
  have sym : tgtSign i (tgtK m*H*T)=(tgtK m:ℤ)*X*T := by
    unfold X tgtSign
    split <;> push_cast <;> ring
  have jp : (0:ℤ)<tgtK m := by omega
  have ht : (0:ℤ)<H := by rw [hh];positivity
  have defl := tth_defect ht jp zz link
  have left : tgtL m g 1 H T a b i=(tgtK m:ℤ)*D-(g:ℤ)*n := by
    rw [tgtL,ff,sym]
    unfold D n
    push_cast
    ring
  rw [sym] at sg
  have pair : (E-F:ℤ)=2*X*T := by
    apply mul_left_cancel₀ jp.ne'
    rw [sg]
    ring
  have right : (q:ℤ)=1+2^u+2*D+8*p*n := by
    have h := congrArg (fun a : ℕ => (a:ℤ)) eq
    push_cast at h
    unfold D n
    linear_combination h-pair
  have bounds := tth_window gap ml mm hh ou hp gp small
  have lim := tth_compare jp ht (by positivity : (0:ℤ)≤g) (by positivity : (0:ℤ)≤p)
    defl left right bounds.1 bounds.2
  obtain ⟨zero,same⟩ := tth_spacing tt hh large sign (show D=(T:ℤ)^2-X*T by rfl) lim
  rw [left,zero,mul_zero,zero_sub,←neg_mul] at link
  rw [zero,mul_zero,add_zero] at right
  exact ⟨same,right,link⟩

#print axioms tth_window
#print axioms tth_signed

end FiveSeedForest
