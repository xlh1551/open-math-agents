import ReedSeven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem reed_exclude (bad : PoppyBad e d) : ¬7∣e := by
  rintro ⟨v,index⟩
  obtain ⟨dp,_,large,width,fail,_⟩ := quill_facts bad
  obtain ⟨b,m,z,u,q,x,_,_,len,record⟩ := poppy_data bad
  have sc := record.scale
  have ht := record.ht
  unfold poppyWidth at len
  have distance : u=elmDistance e (2*bayWidth d) := by omega
  rw [←distance] at width
  have odd : Odd e := Nat.odd_iff.mpr (by have := record.ou;omega)
  have vp : 0<v := by omega
  have big : 2^v+1<d := by
    have ld := Nat.pow_log_le_self 2 dp.ne_zero
    have step : 2^(v+2)≤2^(Nat.log 2 d) := by
      unfold elmDistance bayWidth at distance
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at step
    have pos : 0<2^v := by positivity
    omega
  obtain ⟨P,choice,link⟩ := record.link
  let Y := (x+q)/2
  have sum : 2*Y=x+q := by
    have := record.ox
    have := record.oq
    unfold Y
    omega
  obtain ⟨sq,shift,prod⟩ := reed_exponents index odd record.ou
  obtain ⟨eq,h⟩ := reed_square record.eq link sum
  have dv := reed_div index h prod (reed_coprime choice dp big vp)
  rw [shift] at eq dv
  obtain ⟨low,room⟩ := reed_size large width (show 2*m≤u+Nat.log 2 e by omega) index
  have qp : 0<q := by have := record.oq;omega
  exact reed_seven (by positivity) (by positivity) qp (by positivity) (by positivity)
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    (record.cap.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    low room sq eq dv

theorem reed_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (seven : 7∣padicValNat 2 n) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact reed_exclude (e:=padicValNat 2 n) (d:=d) ⟨n,S,D,free,rfl,fail⟩ seven

#print axioms reed_exclude
#print axioms reed_height

end FiveSeedForest
