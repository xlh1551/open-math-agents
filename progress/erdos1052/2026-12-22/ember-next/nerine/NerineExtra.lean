import NerineGain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_four (H : NettleUpper e d f x j h q)
    (res : d%8=1) (large : 2≤e) : f%4=1 := by
  have dm : d%4=1 := by omega
  have dv : 4∣2^e := pow_dvd_pow 2 large
  have r := congrArg (· % 4) H.df
  rw [Nat.mul_mod,dm,one_mul,Nat.mod_mod,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv] at r
  exact r

theorem nerine_extra (H : NettleUpper e d f x j h q)
    (legal : Ivy (d-1)) (res : d%8=1) (ee : e%8=1)
    (mod : (x+1)%4=0) (ux : u=j-x)
    (lo : 2^(u+1)<q) (hi : q≤2^(u+1+2)) : False := by
  have hit := nerine_read H legal ee (i:=u) (c:=0) (by omega) _ (nerine_cycle (x+1))
  dsimp only at hit
  rw [mod] at hit
  have mid := nerine_prefix legal (u+1)
  have next := nerine_prefix legal (u+2)
  rw [pow_add 2 u,←Nat.div_div_eq_div_mul] at mid next
  have split := H.split
  have lt := H.lt
  have four := nerine_four H res (by omega)
  have xp : 4∣2^(x+1) := pow_dvd_pow 2 (show 2≤x+1 by omega)
  have shift := nerine_shift H (i:=u) (c:=0) (by omega)
  rw [pow_zero,one_mul,one_mul] at shift
  rw [pow_add,pow_succ] at hi
  rw [pow_succ] at lo
  have zp : 0<2^u := by positivity
  have nl : 2≤(q-1)/2^u := (Nat.le_div_iff_mul_le zp).mpr (by omega)
  have nh : (q-1)/2^u<8 := (Nat.div_lt_iff_lt_mul zp).mpr (by omega)
  have right : (d-1)/2^u%4+1 ≡ (q-1)/2^u [MOD 4] := by
    change ((d-1)/2^u%4+1)%4=(q-1)/2^u%4
    omega
  change ((d-1)/2^u%4+1)%4=(q-1)/2^u%4 at right
  clear shift four xp
  omega

theorem nerine_better (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (res : d%8=1) (ee : e%8=1)
    (oh : h%2=1) (scale : 2*k+4*h=e+(j-x)) (ht : 4*h≤e+1)
    (up : j-x≤e+4-4*h+2) : j-x+8≤e+4-4*h := by
  have prev := nerine_wide H band ee oh scale ht up
  have split := H.split
  have lt := H.lt
  by_contra! bad
  obtain ⟨lo,hi⟩ := lantana_bound band
  rw [show k=j-x+1 by omega] at lo hi
  exact nerine_extra H band.legal res ee (by omega) rfl lo hi

#print axioms nerine_four
#print axioms nerine_extra
#print axioms nerine_better

end FiveSeedForest
