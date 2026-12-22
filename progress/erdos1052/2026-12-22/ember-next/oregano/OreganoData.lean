import OreganoTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

open FiveNoFive FiveSuccessorCatalog

theorem oregano_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (low : 23≤p) (dv : p∣padicValNat 2 n) :
    let e := padicValNat 2 n
    let G := e+4-4*bayHeight d
    let u := elmDistance e (2*bayWidth d)
    e≤max (8*Nat.log 2 p+16) (u+G+15)*tansyLift p := by
  obtain ⟨F,m,_,val,_,mm,least,prime,wd,ht,_⟩ := camellia_decode D free
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have dvd : F.value∣2^padicValNat 2 n+1 := by rw [val];exact free.2.1
  dsimp only
  rw [ht,wd]
  exact oregano_forest F mm least prime odd dvd low dv

theorem oregano_failure (bad : PoppyBad e d) (low : 23≤p) (dv : p∣e) :
    e≤max (8*Nat.log 2 p+16) (elmDistance e (2*bayWidth d)+Nat.log 2 e+3)*tansyLift p := by
  have w := (poppy_width bad).1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  apply (oregano_data D free low dv).trans
  apply Nat.mul_le_mul_right
  omega

#print axioms oregano_data
#print axioms oregano_failure

end FiveSeedForest
