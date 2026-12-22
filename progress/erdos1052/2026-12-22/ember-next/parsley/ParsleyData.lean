import ParsleyForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem parsley_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (gt : 1<p) (dv : p∣padicValNat 2 n) (big : 225≤a) (le : p≤a) :
    padicValNat 2 n<9*a^4*(padicValNat 2 n+4-4*bayHeight d) := by
  obtain ⟨F,m,_,val,_,mm,least,prime,_,ht,_⟩ := camellia_decode D free
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have low : 3≤p := by have := Nat.odd_iff.mp (odd.of_dvd_nat dv);omega
  have dvd : F.value∣2^padicValNat 2 n+1 := by rw [val];exact free.2.1
  rw [ht]
  exact parsley_forest F mm least prime odd dvd low dv big le

theorem parsley_factor (bad : PoppyBad e d) (gt : 1<p) (dv : p∣e)
    (big : 225≤a) (le : p≤a) : e<9*a^4*(Nat.log 2 e-12) := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  exact (parsley_data D free gt dv big le).trans_le (Nat.mul_le_mul_left _ (by omega))

theorem parsley_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (gt : 1<p) (dv : p∣padicValNat 2 n)
    (small : 9*(max 225 p)^4*(Nat.log 2 (padicValNat 2 n)-12)≤padicValNat 2 n) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact small.not_gt (parsley_factor (d:=d) ⟨n,S,D,free,rfl,fail⟩ gt dv
    (le_max_left _ _) (le_max_right _ _))

#print axioms parsley_data
#print axioms parsley_factor
#print axioms parsley_height

end FiveSeedForest
