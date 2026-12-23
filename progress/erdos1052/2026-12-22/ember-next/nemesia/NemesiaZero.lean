import NemesiaSuffix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nem_mod (H : EndiveRecord e d j h u g m t f x q) (low : (q-1)/2^u=N)
    (le : i≤x+1) (ie : i≤e) :
    ((d-1)%2^i+1)*(2^i+N-((d-1)/2^u)%2^i) ≡ 1 [MOD 2^i] := by
  have big := H.main.big
  have shift := cms_shift H
  rw [low] at shift
  have dv := pow_dvd_pow 2 le
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  have tiny := Nat.mod_lt ((d-1)/2^u) (by positivity : 0<(2:ℕ)^i)
  have sub : 2^i+N-((d-1)/2^u)%2^i ≡ f [MOD 2^i] := by
    apply Nat.ModEq.add_right_cancel' (((d-1)/2^u)%2^i)
    rw [Nat.sub_add_cancel (tiny.le.trans (Nat.le_add_right _ (N))),add_comm f]
    have z := (Nat.mod_modEq ((d-1)/2^u) (2^i)).add_right f
    rw [shift] at z
    exact (((dvd_refl (2^i)).modEq_zero_nat.trans dv.zero_modEq_nat).add_right _).trans z.symm
  have eq := pre.mul sub
  rw [H.main.df] at eq
  exact eq.trans (by simpa only [zero_add] using
    ((pow_dvd_pow 2 ie).modEq_zero_nat.add_right 1))

theorem nem_zero (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (deep : t+10≤m) (bot : jsnBottom q m (t+10)=2^11*N) :
    (q-1)/2^u=N ∧ (d-1)/2^u%15=0 ∧ 143∣(d-1)/2^u := by
  have off := H.offset
  have ux := H.ux
  unfold jsnBottom at bot
  rw [show m-(t+10)=u-11 by omega] at bot
  have base := congrArg (· / 2^11) bot
  rw [Nat.div_div_eq_div_mul,←pow_add,show u-11+11=u by omega,
    Nat.mul_div_cancel_left _ (by decide : 0<(2:ℕ)^11)] at base
  have shifted := nerine_shift H.main (show bayWidth d-x=u-11+11 by omega)
  rw [bot] at shifted
  have origin := cms_shift H
  rw [base] at origin
  have eq := congrArg ((2:ℕ)^11*·) origin
  rw [mul_add,mul_add] at eq
  have hit : (d-1)/2^(u-11)=2^11*((d-1)/2^u) := by omega
  have lg := H.large
  have gap := dvd_mul_right (2^11) ((d-1)/2^u)
  have dv3 := (show Nat.Coprime 3 (2^11) by decide).dvd_of_dvd_mul_left
    (ursinia_gap (p:=3) (k:=11) bad (by decide) (by decide)
      (by omega) (by decide +kernel) hit gap)
  have dv5 := (show Nat.Coprime 5 (2^11) by decide).dvd_of_dvd_mul_left
    (ursinia_gap (p:=5) (k:=11) bad (by decide) (by decide)
      (by omega) (by decide +kernel) hit gap)
  have dv11 := (show Nat.Coprime 11 (2^11) by decide).dvd_of_dvd_mul_left
    (ursinia_gap (p:=11) (k:=11) bad (by decide) (by decide)
      (by omega) (by decide +kernel) hit gap)
  have dv13 := (show Nat.Coprime 13 (2^11) by decide).dvd_of_dvd_mul_left
    (ursinia_gap (p:=13) (k:=11) bad (by decide) (by decide)
      (by omega) (by decide +kernel) hit gap)
  exact ⟨base,Nat.mod_eq_zero_of_dvd
    ((show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd dv3 dv5),
    (show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd dv11 dv13⟩

theorem nem_room (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 15≤t)
    (deep : t+10≤m) : 82≤x+1 ∧ 4≤bayHeight d := by
  have off := H.offset
  have ux := H.ux
  have sp := H.main.split
  have lt := H.main.lt
  have gr := H.grade
  have sc := H.scale
  have eqs : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
    unfold elmDistance
    omega
  have room := (waterlily_room bad eqs).2.1
  omega

#print axioms nem_mod
#print axioms nem_zero
#print axioms nem_room

end FiveSeedForest
