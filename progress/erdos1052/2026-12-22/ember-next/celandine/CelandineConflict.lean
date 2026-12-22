import CelandineForm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem celandine_conflict (H : Aconite D Y p w u v t n z) : False := by
  have vp := H.vp
  obtain ⟨room,b,tval⟩ := celandine_form H
  obtain ⟨S,leg,eq⟩ := borage_s H
  obtain ⟨my,yd⟩ := celandine_fifteen H
  let g := 3*v-5
  let G := 2^g
  have bg : G*4=(2^(v-1))^3 := by
    unfold G g
    rw [show 4=2^2 by decide,←pow_add,←pow_mul]
    congr 1
    omega
  have dvd : G*16 ∣ 2^(w-v) := by
    unfold G g
    rw [show 16=2^4 by decide,←pow_add]
    exact pow_dvd_pow 2 (by omega)
  have hs := oxal_window leg g
  have hy := oxal_window H.iy (v+g)
  rw [pow_add,←Nat.div_div_eq_div_mul] at hy
  apply zizia_last_cut H.vp H.vr rfl bg tval (nerine_fifteen leg) my hs hy _ (dvd.trans yd).modEq_zero_nat
  rw [eq]
  have md := (dvd_mul_of_dvd_left dvd (2*Y)).modEq_zero_nat
  exact (md.add_left (t+2^(v-1)*t^2)).trans (by rw [add_zero])

theorem celandine_upper (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u a m q) :
    2*2^(m-2)<(q-2^(m-2))^3 := by
  by_contra! close
  obtain ⟨_,_,_,_,_,data⟩ := aconite_data bad H close
  exact celandine_conflict data

#print axioms celandine_conflict
#print axioms celandine_upper

end FiveSeedForest
