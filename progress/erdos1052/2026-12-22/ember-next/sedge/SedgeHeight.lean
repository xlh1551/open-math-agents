import SedgeRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem sedge_upper (bad : PoppyBad e d) (gt : 1<p) (dvd : p∣e)
    (up : e≤2*bayWidth d+Nat.log 2 e) : e≤14*p^2*Nat.log 2 e := by
  have le : elmDistance e (2*bayWidth d)≤Nat.log 2 e := by
    obtain ⟨cap,high⟩ := poppy_width bad
    unfold elmDistance at *
    by_cases h : e<2*bayWidth d
    · have := high h
      omega
    omega
  simpa only [max_eq_right le] using sedge_data bad gt dvd

theorem sedge_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (gt : 1<p) (dvd : p∣padicValNat 2 n)
    (small : 392*p^4*Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact small.not_gt (sedge_factor (d:=d) ⟨n,S,D,free,rfl,fail⟩ gt dvd)

theorem sedge_upper_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (gt : 1<p) (dvd : p∣padicValNat 2 n)
    (up : padicValNat 2 n≤2*bayWidth d+Nat.log 2 (padicValNat 2 n))
    (small : 14*p^2*Nat.log 2 (padicValNat 2 n)<padicValNat 2 n) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact small.not_ge (sedge_upper (d:=d) ⟨n,S,D,free,rfl,fail⟩ gt dvd up)

#print axioms sedge_upper
#print axioms sedge_height
#print axioms sedge_upper_height

end FiveSeedForest
