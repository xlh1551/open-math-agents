import TracheliumWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C E F H N R T U a b d e g h i j m p q r u y : ℕ}

theorem tcl_linear (base : 8≤R) : 8*R≤2^R := by
  induction R, base using Nat.le_induction with
  | base => decide
  | succ R h ih => rw [pow_succ];omega

theorem tcl_lower (orr : Odd r) (gap : r=m*p+g) (ml : 4≤m) (em : Even m)
    (go : 0<g) (tt : T=2^((m+g-1)/2)) (hh : H=2^((u+1)/2)) (ou : u%2=1)
    (hp : H≤p) (gp : g≤p) (small : 16*q^2<2^u*(p*r))
    (eq : q+E+8*p*b=1+2^u+2*1*T^2+F+8*p*a)
    (sg : (tgtK m:ℤ)*(E-F:ℤ)=2*tgtSign i (tgtK m*H*T))
    (zero : ¬0<tgtDelta m g 1 H T a b i y) :
    g=u+2-m ∧ ∃ s : ℕ, s<2 ∧ TclLine m g u p q (tclRoot m u s) := by
  have form : sldForm m (tgtSign y T) (tgtK m) (tgtK m*H:ℕ) (tgtL m g 1 H T a b i)=0 := by
    by_contra ne
    apply zero
    rw [tgtDelta,mul_one]
    exact Int.natAbs_pos.mpr ne
  have val := (tgt_abs y T).trans tt
  have jp : (0:ℤ)<tgtK m := by unfold tgtK;split <;> omega
  have high : 2≤H := by rw [hh];exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤(u+1)/2 by omega)
  have hi : (2:ℤ)≤H := by omega
  rw [Nat.cast_mul] at form
  obtain ⟨k,z,kp,hk,hz,link,dv⟩ := tth_obstruction jp hi (by omega) (by omega) val form
  obtain ⟨mm,ff,_,md⟩ := tth_multiplier em kp hz dv
  have even := Nat.even_iff.mp (em.mul_right p)
  have parity := Nat.even_iff.mp em
  have odd := Nat.odd_iff.mp orr
  have gm : g+m=2*(m*k)+1 := by omega
  rw [hk] at tt
  have large : 2*(g+1)<T := by
    have := tth_exponential (d:=m*k) (by omega)
    omega
  have zz : z≤ -2 ∨ 2≤z := by
    have : (2:ℤ)≤2^k := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 1≤k by omega)
    omega
  obtain ⟨same,right,rel⟩ := tth_signed gap ml mm ff tt large hh ou hp gp small eq sg zz link
  have exp : (u+1)/2=m*k :=
    Nat.pow_right_injective (by decide : 1<(2:ℕ)) (hh.symm.trans (same.trans tt))
  have dk : ((u+1)/2)/m=k := by rw [exp,Nat.mul_div_cancel_left _ (by omega)]
  obtain ⟨s,hs,root⟩ : ∃ s : ℕ, s<2 ∧ tclRoot m u s=z := by
    rcases hz with hz|hz
    · exact ⟨0,by decide,by simp [tclRoot,tgtSign,dk,hz]⟩
    exact ⟨1,by decide,by simp [tclRoot,tgtSign,dk,hz]⟩
  refine ⟨by omega,s,hs,?_⟩
  have ci : (H:ℤ)=2^((u+1)/2) := by exact_mod_cast hh
  rw [root,TclLine,←ci,mm]
  push_cast
  linear_combination (z^2*g)*right - (8*(p:ℤ))*rel

theorem tcl_zero (bad : PoppyBad e d) (side : KalmiaSide e d j h u q C)
    (base : 8≤R) (large : 2^(2*R)≤p) (le : u≤U) (ub : u≤2*R) (mn : m≤N) (nb : N≤4*R)
    (fac : e=p*r) (orr : Odd r) (gap : r=m*p+g) (ml : 4≤m) (em : Even m)
    (go : 0<g) (tt : T=2^((m+g-1)/2)) (tp : 4≤T) (gt : g≤T)
    (hh : H=2^((u+1)/2)) (ou : u%2=1) (hp : H≤p) (gp : g≤p)
    (small : 16*q^2<2^u*(p*r)) (cap : C=2^u → 4*a<m*C)
    (eq : q+E+8*p*b=1+2^u+2*C*T^2+F+8*p*a)
    (sg : (tgtK m:ℤ)*(E-F:ℤ)=2*tgtSign i (tgtK m*H*T))
    (zero : ¬0<tgtDelta m g C H T a b i y) : e%2^R∈tclZeros R U N := by
  rcases side with ⟨rfl,low⟩|⟨high,_⟩
  · obtain ⟨gg,s,hs,line⟩ := tcl_lower orr gap ml em go tt hh ou hp gp small eq sg zero
    have bound := tcl_linear base
    have big : 8*R≤e := by
      rw [fac]
      exact (bound.trans ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (by omega : R≤2*R)).trans large)).trans (Nat.le_mul_of_pos_right _ (by omega))
    have width : R+R≤j := by have := low.split;omega
    exact tcl_word bad low (by omega) width le mn (by omega) (by omega) ou hs gg
      (by rw [fac,gap]) line
  exfalso
  apply zero
  unfold tgtDelta
  apply Int.natAbs_pos.mpr
  have hc : H≤C := by rw [high,hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  have lim := tgt_upper_le (b:=b) (i:=i) em tp gt hc (cap high)
  have kp : 0<tgtK m := by unfold tgtK;split <;> omega
  have cp : 0<C := by rw [high];positivity
  exact tgt_upper em tp (by positivity) (by positivity) lim

#print axioms tcl_linear
#print axioms tcl_lower
#print axioms tcl_zero

end FiveSeedForest
