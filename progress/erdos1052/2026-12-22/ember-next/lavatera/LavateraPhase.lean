import KolkwitziaInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lav_left (H : DorRun e d u g m t f x q a) (test : jncPrimitive p)
    (room : p≤a+4-t) (sz : 8*p≤e) : p∣(d-1)/2^u := by
  have cycle := jnc_cycle test
  obtain ⟨pr,oddp,_,_⟩ := test
  have gap : 2^(p-2)∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : p-2≤a+2-t)) _
  have hit := ursinia_gap H.bad pr oddp sz cycle (dor_ste_one H).2.1 gap
  rcases pr.dvd_mul.mp hit with two|div
  · exact (oddp ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two))).elim
  exact div

theorem lav_ex (H : DorRun e d u g m t f x q a) :
    x+1=2*(bayHeight d-1)+3+(t-3) := by
  have ux := H.main.ux
  have off := H.main.offset
  have sc := H.main.scale
  have grade := H.main.grade
  have sp := H.main.main.split
  have lt := H.main.main.lt
  have tp := H.floor
  have hp := H.main.main.high
  omega

theorem lav_factor (H : DorRun e d u g m t f x q a) (div : p∣(d-1)/2^u)
    (phase : 2^(2*(bayHeight d-1)) ≡ 1 [MOD p]) :
    f ≡ 9*2^(t-3) [MOD p] := by
  have shift := cms_shift H.main
  rw [H.low,lav_ex H,pow_add,pow_add] at shift
  have eq := ((phase.mul_right (2^3)).mul_right (2^(t-3))).add_right (2^(t-3))
  rw [←shift,show 1*2^3*2^(t-3)+2^(t-3)=9*2^(t-3) by ring] at eq
  have sub := div.zero_modEq_nat.add_right f
  rw [zero_add] at sub
  exact sub.trans eq

theorem lav_both (H : DorRun e d u g m t f x q a) :
    143∣(d-1)/2^u ∧ d*(9*2^(t-3)) ≡ 2^e+1 [MOD 143] := by
  have ap := H.ap
  have sm := H.small
  have lg := H.main.large
  have hp := (dor_wei_phase H).1
  have dv := (show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd
    (lav_left (p:=11) H (by unfold jncPrimitive;decide +kernel) (by omega) (by omega))
    (lav_left (p:=13) H (by unfold jncPrimitive;decide +kernel) (by omega) (by omega))
  have phase := wei_reduce (by decide +kernel : 2^60 ≡ 1 [MOD 143])
    (by omega : 0=2*(bayHeight d-1)%60)
  rw [pow_zero] at phase
  have eq := (lav_factor (p:=143) H dv phase).symm.mul_left d
  rw [H.main.main.df] at eq
  exact ⟨dv,eq⟩

#print axioms lav_left
#print axioms lav_ex
#print axioms lav_factor
#print axioms lav_both

end FiveSeedForest
