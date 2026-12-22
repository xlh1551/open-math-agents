import VervainGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_bound (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) (adm : VervainAdmissible F e p) :
    e<tansyCoeff p*(e+4-4*F.cost m) := by
  let G := e+4-4*F.cost m
  let W := max (10*tansyLift p) (G+8)
  let u := elmDistance e (2*F.width)
  have gp : 3≤G := by
    have := fern_forest F mm least odd dvd
    unfold G
    omega
  have kp : 0<tansySlope p := Nat.succ_pos _
  have first : 10*tansyLift p≤W := le_max_left _ _
  have second : e+4-4*F.cost m+8≤W := le_max_right _ _
  obtain ⟨sw,le⟩ := tansy_gap low gp
  rcases le_total u W with near|far
  · have cap := vervain_transfer F mm least odd dvd low dv adm sw second near
    exact lt_of_le_of_lt (show e≤2*e by omega)
      (tansy_small kp (show 0<G by omega) (tansy_absorb first cap) le)
  have cap := vervain_transfer F mm least odd dvd low dv adm
    (sw.trans far) (second.trans far) (le_refl u)
  exact vervain_square kp (tansy_absorb (first.trans far) cap) (vervain_width F mm least odd dvd)

theorem vervain_factor (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (gt : 1<p) (dv : p∣e) (adm : VervainAdmissible F e p)
    (big : 256≤a) (le : p≤a) :
    e<256*a^4*(e+4-4*F.cost m) := by
  have low : 3≤p := by have := Nat.odd_iff.mp (odd.of_dvd_nat dv);omega
  exact (vervain_bound F mm least odd dvd low dv adm).trans_le
    (Nat.mul_le_mul_right _ (tansy_coefficient big le))

#print axioms vervain_bound
#print axioms vervain_factor

end FiveSeedForest
