import CelandineUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem celandine_form (H : Aconite D Y p w u v t n z) :
    4*v≤w ∧ ∃ b, t+1=2^(v-1)+2*(2^(v-1))^2*b := by
  obtain ⟨uv,a,tv⟩ := borage_resonance H
  have vp := H.vp
  have vr := H.vr
  have room := H.room
  have un := aconite_width H
  refine ⟨by omega,?_⟩
  have dv : 2^(v-1)∣a := by
    by_cases zero : a=0
    · rw [zero];exact dvd_zero _
    obtain ⟨i,c,odd,av⟩ := Nat.exists_eq_two_pow_mul_odd zero
    have co := Nat.odd_iff.mp odd
    have large : v-1 ≤ i := by
      by_contra! sm
      have := celandine_x H uv tv av co sm
      have := celandine_y H uv tv av co sm
      omega
    rw [av]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 large) _
  obtain ⟨b,eq⟩ := dv
  refine ⟨b,?_⟩
  rw [tv,eq,show 2^v=2*2^(v-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
  ring

theorem celandine_fifteen (H : Aconite D Y p w u v t n z) :
    Y/2^v%15=0 ∧ 2^(w-v)∣Y/2^v+1+t := by
  have vw := (borage_order H).le.trans H.le
  have high := H.high
  have d := (pow_dvd_pow 2 vw).trans high
  obtain ⟨a,eq⟩ := (Nat.dvd_add_left (dvd_mul_right (2^v) t)).mp d
  have cut := yam_divide (by positivity : 0<2^v) eq
  have yr := nerine_fifteen H.iy
  have md : 2^v%15=1 := by rw [nerine_cycle,H.vr];rfl
  have aux := congrArg (· % 15) eq
  rw [Nat.mul_mod,md,one_mul,Nat.mod_mod] at aux
  refine ⟨by omega,?_⟩
  rw [eq,←mul_add] at high
  rw [cut]
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^v)
  rw [←pow_add,Nat.add_sub_of_le vw]
  exact high

#print axioms celandine_form
#print axioms celandine_fifteen

end FiveSeedForest
