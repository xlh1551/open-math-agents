import TansyHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem tansy_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (gt : 1<p) (dv : p∣padicValNat 2 n) :
    let e := padicValNat 2 n
    let h := bayHeight d
    4*tansyCoeff p*h+2*e<tansyCoeff p*(e+4) ∧
      (e<2*bayWidth d → p<4096 → 16*tansyLift p*h+e≤(4*e+58)*tansyLift p) := by
  obtain ⟨F,m,_,val,_,mm,least,prime,wd,ht,_⟩ := camellia_decode D free
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have low : 3≤p := by have := Nat.odd_iff.mp (odd.of_dvd_nat dv);omega
  have dvd : F.value∣2^padicValNat 2 n+1 := by rw [val];exact free.2.1
  dsimp only
  rw [ht,wd]
  exact ⟨tansy_linear F mm least prime odd dvd low dv,
    tansy_upper_small F mm least prime odd dvd low dv⟩

theorem tansy_failure (bad : PoppyBad e d) (gt : 1<p) (dv : p∣e) :
    2*e<tansyCoeff p*(Nat.log 2 e-12) := by
  have w := (poppy_width bad).1
  obtain ⟨n,S,D,free,rfl,_⟩ := bad
  have b := (tansy_data D free gt dv).1
  have step : 2*padicValNat 2 n<tansyCoeff p*(padicValNat 2 n+4-4*bayHeight d) := by
    rw [Nat.mul_sub,←mul_assoc,mul_comm (tansyCoeff p) 4]
    omega
  exact step.trans_le (Nat.mul_le_mul_left _ (by omega))

#print axioms tansy_data
#print axioms tansy_failure

end FiveSeedForest
