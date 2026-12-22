import OrchidSamples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem orchid_digits (lo : Y≤w) (hi : w<2*Y)
    (hit : Y∣y+w+1) : y%Y+w+1=2*Y := by
  have a : y+(w+1) ≡ 0 [MOD Y] := Nat.modEq_zero_iff_dvd.mpr (by rwa [←add_assoc])
  have b : 2*Y-(w+1)+(w+1) ≡ 0 [MOD Y] := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have c := Nat.ModEq.add_right_cancel' _ (a.trans b.symm)
  change y%Y=(2*Y-(w+1))%Y at c
  rw [Nat.mod_eq_of_lt (show 2*Y-(w+1)<Y by omega)] at c
  omega

theorem orchid_word (band : LantanaBand d j a D k q) (path : WattlePath d) (ma : m≤a) (mn : m≤n) :
    ∃ z∈orchidSamples n, z%2^m+D/2^(a-m)+1=2*2^m := by
  let Z := 2^(a-m)
  have zp : 0<Z := by unfold Z;positivity
  refine ⟨(d-1)/Z%2^n,orchid_sample path _ _,?_⟩
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 mn)]
  have eq : 2^a=2^m*Z := by unfold Z;rw [←pow_add,Nat.add_sub_of_le ma]
  have low := band.low
  have high := band.high
  rw [eq] at low high
  apply orchid_digits ((Nat.le_div_iff_mul_le zp).mpr low)
    ((Nat.div_lt_iff_lt_mul zp).mpr (by rwa [mul_assoc]))
  have sum := band.sum
  obtain ⟨l,r⟩ := nerine_floor (d-1) zp
  obtain ⟨v,w⟩ := nerine_floor D zp
  rw [show j=(j-a)+a by have := band.room;omega,pow_add,eq,←mul_assoc] at sum
  rw [add_mul,one_mul] at r w
  have pos := band.pos
  have below : (d-1)/Z+D/Z<2^(j-a)*2^m := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [add_mul];omega
  have above : 2^(j-a)*2^m<(d-1)/Z+D/Z+2 := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [add_mul,add_mul];omega
  change 2^m∣(d-1)/Z+D/Z+1
  rw [show (d-1)/Z+D/Z+1=2^(j-a)*2^m by omega]
  exact dvd_mul_left _ _

#print axioms orchid_digits
#print axioms orchid_word

end FiveSeedForest
