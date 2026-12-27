import AcrocliniumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_high (op : Odd p) (hh : H=2^((u+1)/2)) (eq8 : q ≡ 1+2^u [MOD 8])
    (eq : q+2*H*D+2*p*b=1+2^u+2*2^u*D^2+2*p*a) (pv : 2^v∣elmDistance m t)
    (high : 2*c+1≤u) (hc : c=v+2) :
    (2:ℤ)^c∣((m*2^u:ℕ):ℤ) ∧ (2:ℤ)^c∣((m*H:ℕ):ℤ) ∧
      (2:ℤ)^c∣acrL m t D (2^u) H a b := by
  have db : 2^c∣2^u := pow_dvd_pow 2 (show c≤u by omega)
  have dh : 2^c∣H := by
    rw [hh]
    exact pow_dvd_pow 2 (show c≤(u+1)/2 by omega)
  have four : 4∣2^c := pow_dvd_pow 2 (show 2≤c by omega)
  have hd8 : 8∣2*H*D := dvd_mul_of_dvd_left (mul_dvd_mul_left 2 (four.trans dh)) D
  have bd8 : 8∣2*2^u*D^2 := dvd_mul_of_dvd_left (mul_dvd_mul_left 2 (four.trans db)) (D^2)
  have part := eq8.add (hd8.modEq_zero_nat.trans bd8.zero_modEq_nat)
  have full : q+2*H*D+2*p*b ≡ 1+2^u+2*2^u*D^2+2*p*a [MOD 8] := by rw [eq]
  have sig := part.add_left_cancel full
  rw [mul_assoc 2 p b,mul_assoc 2 p a] at sig
  have rem : p*b ≡ p*a [MOD 4] := Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0) sig
  have same := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr op).pow_left 2) rem
  have dz : (4:ℤ)∣(a:ℤ)-b := same.dvd
  have dm : (2:ℤ)^v∣(m:ℤ)-t := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow,show ((2:ℤ).natAbs)=2 by decide,
      show ((m:ℤ)-t).natAbs=elmDistance m t by unfold elmDistance; omega]
    exact pv
  have term : (2:ℤ)^c∣((m:ℤ)-t)*((a:ℤ)-b) := by
    rw [hc,pow_add]
    exact mul_dvd_mul dm dz
  have cast (S : ℕ) (dv : 2^c∣S) : (2:ℤ)^c∣(S:ℤ) := by exact_mod_cast dv
  refine ⟨cast _ (dvd_mul_of_dvd_right db m),cast _ (dvd_mul_of_dvd_right dh m),?_⟩
  have cb : (2:ℤ)^c∣(2:ℤ)^u := by exact_mod_cast db
  unfold acrL
  push_cast
  exact dvd_add (dvd_mul_of_dvd_right
    (dvd_sub (dvd_mul_of_dvd_left cb _) (dvd_mul_of_dvd_left (cast H dh) _)) _) term

#print axioms acr_high

end FiveSeedForest
