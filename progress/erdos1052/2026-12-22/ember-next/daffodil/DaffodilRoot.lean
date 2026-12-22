import DaffodilData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_root (H : DaffodilData j u l f D R q B k)
    (large : l<j) (cp : 0<c) (dv : 2^c∣D+T) (cap : D+T≤2^l)
    (pos : 0<T) :
    2^u*T^2+k≠q*T := by
  intro hit
  have le : 2^u*T≤q := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc,←sq]
    omega
  let V := 2^u*D+(q-2^u*T)
  have form : V+2^u*T=2^u*D+q := by unfold V;omega
  have ev : 2∣2^u*D+2^u*T := by
    rw [←mul_add]
    exact dvd_mul_of_dvd_right ((dvd_pow_self 2 cp.ne').trans dv) _
  have odd : Odd V := Nat.odd_iff.mpr (by have := H.oq;omega)
  have eq : V*(D+T)=B*2^j := by
    nlinarith only [congrArg (fun t : ℕ => t*(D+T)) form,H.eq,hit]
  have dvd : 2^j ∣ V*(D+T) := by rw [eq];exact dvd_mul_left _ _
  have link := ((Nat.coprime_two_right.mpr odd).symm.pow_left j).dvd_of_dvd_mul_left dvd
  have low := Nat.le_of_dvd (show 0<D+T by omega) link
  have := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) large
  omega

theorem daffodil_step (H : DaffodilData j u l f D R q B k)
    (large : 4*f+3<l) (half : l<2*c) (cl : c≤l)
    (dv : 2^c∣D+T) (cap : D+T≤2^l) (pos : 0<T) :
    2^f<2^u*T := by
  by_contra! small
  have width := H.width
  have lt : l<j := by omega
  have mt : T≤2^f := (Nat.le_mul_of_pos_left _ (by positivity : 0<2^u)).trans small
  have up := Nat.mul_le_mul small mt
  have uq := Nat.mul_le_mul H.small mt
  rw [mul_assoc,←sq,←pow_add,←two_mul] at up
  rw [←pow_add,←two_mul] at uq
  have cut := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*f+2≤c)
  rw [pow_add] at cut
  have bound := H.cap
  have sum : 2^u*T^2+k+(2^u*D*(D+T)+q*(D+T))=q*T+(B*2^j+2^u*T*(D+T)) := by
    nlinarith only [H.eq]
  have left := dvd_add (dvd_mul_of_dvd_right dv (2^u*D)) (dvd_mul_of_dvd_right dv q)
  have right := dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow 2 (show c≤j by omega)) B)
    (dvd_mul_of_dvd_right dv (2^u*T))
  have both := (Nat.modEq_zero_iff_dvd.mpr left).trans (Nat.modEq_zero_iff_dvd.mpr right).symm
  have mod : (2^u*T^2+k)%2^c=q*T%2^c := both.add_right_cancel (by rw [sum])
  rw [Nat.mod_eq_of_lt (by omega : 2^u*T^2+k<2^c),
    Nat.mod_eq_of_lt (by omega : q*T<2^c)] at mod
  exact daffodil_root H lt (by omega) dv cap pos mod

#print axioms daffodil_root
#print axioms daffodil_step

end FiveSeedForest
