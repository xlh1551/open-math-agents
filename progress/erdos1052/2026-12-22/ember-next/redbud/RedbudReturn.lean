import RedbudAffine

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem redbud_return (od : Odd D)
    (left : Primrose D d J ξ (a+l*1) (f 1))
    (right : Primrose D d J ξ (a+l*(h+1)) (f (h+1)))
    (back : redbudDelta D (2^l-1) f h=redbudDelta D (2^l-1) f 0) :
    D∣(2^(l*h)-1)^2 := by
  let L := 2^l-1
  have md : L*f (h+1) ≡ L*f 1 [MOD D] := back
  rw [show a+l*(h+1)=a+l*1+l*h by ring] at right
  have lift := md.trans ((primrose_shift od left right).mul_left L)
  rw [←mul_assoc] at lift
  have cut := Nat.ModEq.cancel_right_of_coprime right.cop lift
  have le := Nat.one_le_pow (l*h) 2 (by decide)
  have dv := (Nat.modEq_iff_dvd' (show L≤L*2^(l*h) from Nat.le_mul_of_pos_right _ le)).mp cut
  rw [show L*2^(l*h)-L=L*(2^(l*h)-1) by rw [Nat.mul_sub,mul_one]] at dv
  have first : 1 ≡ 2^l [MOD L] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow l 2 (by decide))).mpr (dvd_refl _)
  have deep := first.pow h
  rw [one_pow,←pow_mul] at deep
  rw [sq]
  exact dv.trans (mul_dvd_mul_right ((Nat.modEq_iff_dvd' le).mp deep) _)

theorem redbud_short (bad : PoppyBad e d) (legal : Ivy (d-1)) (H : Osmanthus D G T l)
    (cop : D.Coprime ξ.natAbs) (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J])
    (sz : ξ.natAbs<2^a) (hp : 0<h) (ret : D∣(2^(l*h)-1)^2) :
    J<a+226*(l*h)+3 := by
  have lp := H.pos
  have dp := (quill_facts bad).1.pos
  have big := H.large.trans_le (Nat.le_of_dvd H.odd.pos (show T∣D by
    rw [H.shape];exact dvd_mul_left _ _))
  by_cases one : D∣2^(l*h)-1
  · have small := Nat.le_of_dvd hp ((H.order h hp).mp one)
    have le := Nat.mul_le_mul_left l small
    by_cases few : T≤7
    · by_contra! room
      obtain ⟨z,st⟩ := primrose_choose big dp cop inv sz (i:=a) (by omega)
      have := primrose_small bad H st few
      have := Nat.le_mul_of_pos_right l hp
      omega
    have := primrose_full legal H big dp cop inv sz (by omega)
    omega
  have pos : 0<l*h := Nat.mul_pos lp hp
  have even := dvd_pow_self 2 pos.ne'
  have odd : Odd (2^(l*h)-1) := Nat.odd_iff.mpr (by have := Nat.two_pow_pos (l*h);omega)
  obtain ⟨g,t,_,new⟩ := osmanthus_period odd pos (dvd_refl _) ret one
    (by rw [sq] at ret;exact ret : D∣(2^(l*h)-1)*(2^(l*h)-1))
  exact silene_limit bad legal new ret cop inv sz

#print axioms redbud_return
#print axioms redbud_short

end FiveSeedForest
