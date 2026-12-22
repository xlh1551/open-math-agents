import LotusSaving

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lotus_log {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (div : 16*kerriaQ y∣padicValNat 2 n-1) (big : 52*y+225≤padicValNat 2 n)
    (cap : padicValNat 2 n<2^(2*y+v+1)) :
    4*bayHeight d+2*Nat.log 2 (padicValNat 2 n)+5≤padicValNat 2 n+2*v := by
  have b := lotus_saving D free div big
  have l := (Nat.log_lt_iff_lt_pow (by decide : 1<2)
    (by omega : padicValNat 2 n≠0)).mpr cap
  omega

theorem lotus_primorial {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (large : 9≤y) (form : padicValNat 2 n=80*primorial y+1) :
    4*bayHeight d+2*Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+7 := by
  have div : 16*kerriaQ y∣padicValNat 2 n-1 := by
    rw [form,Nat.add_sub_cancel]
    exact mul_dvd_mul (by decide) (kerria_product y)
  have big : 52*y+225≤padicValNat 2 n := by have := le_primorial_self (n:=y);omega
  have top : padicValNat 2 n<2^(2*y+6+1) := by
    have b := primorial_le_four_pow y
    rw [show (4:ℕ)=2^2 by decide,←pow_mul] at b
    have pos := primorial_pos y
    rw [pow_add,pow_add]
    omega
  have := lotus_log D free div big top
  omega

theorem lotus_nogap {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (div : 16*kerriaQ y∣padicValNat 2 n-1) (big : 52*y+225≤padicValNat 2 n)
    (cap : padicValNat 2 n<2^(2*y+1)) :
    4*bayHeight d+2*Nat.log 2 (padicValNat 2 n)+5≤padicValNat 2 n := by
  simpa using lotus_log (v:=0) D free div big cap

#print axioms lotus_log
#print axioms lotus_primorial
#print axioms lotus_nogap

end FiveSeedForest
