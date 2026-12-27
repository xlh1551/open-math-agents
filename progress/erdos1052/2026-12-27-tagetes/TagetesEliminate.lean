import TagetesBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tgt_poly {k f g p q B C H T E F a b s x : ZMod r} [Fact r.Prime]
    (two : (2:ZMod r)≠0) (z : q+2*H*x=1+B+2*C*x^2)
    (idx : q+E+8*p*b=1+B+2*C*T^2+F+8*p*a)
    (sign : k*(E-F)=2*s) (rel : 4*k*p+f*g=0) :
    k*C*x^2=k*H*x+(k*C*T^2-s-f*g*a+f*g*b) := by
  apply mul_left_cancel₀ two
  apply sub_eq_zero.mp
  calc
    _ = k*(1+B+2*C*x^2-(q+2*H*x)) +
        k*(q+E+8*p*b-(1+B+2*C*T^2+F+8*p*a)) -
        (k*(E-F)-2*s) + 2*(a-b)*(4*k*p+f*g) := by ring
    _ = 0 := by rw [idx,z,sign,rel];ring

theorem tgt_eliminate (rp : r.Prime) (ml : 4≤m) (mr : m<r) (em : Even m)
    (gap : r=m*p+g) (alt : C=1 ∨ C=2^u)
    (md : q+2*H*x ≡ 1+B+2*C*x^2 [MOD r])
    (power : (tgtSign j T:ZMod r)*(x:ZMod r)^m=1)
    (eq : q+E+8*p*b=1+B+2*C*T^2+F+8*p*a)
    (sg : (tgtK m:ℤ)*(E-F:ℤ)=2*tgtSign i (tgtK m*H*T)) :
    r∣tgtDelta m g C H T a b i j := by
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨nm,fp,_,km⟩ := tgt_norm em
  have kp := Nat.le_mul_of_pos_right m fp
  have tn : ((2:ℕ):ZMod r)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun dv => by have := Nat.le_of_dvd (by decide : 0<2) dv;omega
  have two : (2:ZMod r)≠0 := by simpa using tn
  have kn : (tgtK m:ZMod r)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun dv => by have := Nat.le_of_dvd (by omega : 0<tgtK m) dv;omega
  have cn : (C:ZMod r)≠0 := by
    rcases alt with low|high
    · rw [low,Nat.cast_one];exact one_ne_zero
    rw [high,Nat.cast_pow]
    exact pow_ne_zero _ tn
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  have rel : ((4*tgtK m*p+tgtF m*g:ℕ):ZMod r)=0 := by
    rw [ZMod.natCast_eq_zero_iff]
    refine ⟨tgtF m,?_⟩
    rw [gap,←nm]
    ring
  have f := congrArg (fun k : ℕ => (k:ZMod r)) eq
  have sign := congrArg (fun k : ℤ => (k:ZMod r)) sg
  change ((q+E+8*p*b:ℕ):ZMod r)=((1+B+2*C*T^2+F+8*p*a:ℕ):ZMod r) at f
  change (((tgtK m:ℤ)*(E-F:ℤ):ℤ):ZMod r)=((2*tgtSign i (tgtK m*H*T):ℤ):ZMod r) at sign
  unfold tgtDelta
  apply sld_vanish (x:=(x:ZMod r)) _ _ power
  · push_cast
    exact mul_ne_zero kn cn
  · unfold tgtL
    push_cast at z rel f sign ⊢
    exact tgt_poly two z f sign rel

#print axioms tgt_poly
#print axioms tgt_eliminate

end FiveSeedForest
