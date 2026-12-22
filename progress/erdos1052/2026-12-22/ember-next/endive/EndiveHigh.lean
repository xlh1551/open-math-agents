import EndiveSuffix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem endive_floor (pos : 0<d) (sum : d+D=K*B) (bp : 0<B) :
    (d-1)/B+(D/B+1)=K := by
  obtain ⟨a,b⟩ := nerine_floor (d-1) bp
  obtain ⟨c,r⟩ := nerine_floor D bp
  rw [add_mul,one_mul] at b r
  have lo : (d-1)/B+D/B<K := by
    apply lt_of_mul_lt_mul_right _ bp.le
    rw [add_mul];omega
  have hi : K<(d-1)/B+D/B+2 := by
    apply lt_of_mul_lt_mul_right _ bp.le
    rw [add_mul,add_mul];omega
  omega

theorem endive_high (band : LantanaBand d j a D k q) (shape : j=a+h) (oh : h%2=1)
    (size : 8≤a) (pref : p=D/2^(a-8)) :
    256≤p ∧ p<512 ∧ endiveHigh p=true := by
  have sum := band.sum
  rw [shape,add_comm a h,pow_add] at sum
  have base := endive_floor band.pos sum (by positivity)
  have low := band.low
  have high := band.high
  have first : D/2^a=1 := by
    have up := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^a)).mpr high
    have dn := (Nat.le_div_iff_mul_le (by positivity : 0<2^a)).mpr
      (by simpa using low : 1*2^a≤D)
    omega
  rw [first] at base
  have rem := nerine_cycle h
  have digit := nerine_prefix band.legal a
  have phase : h%4=1 := by
    rcases (show h%4=1 ∨ h%4=3 by omega) with z|z
    · exact z
    rw [z] at rem;omega
  rw [show 2^a=256*2^(a-8) by
    rw [show (256:ℕ)=2^8 by decide,←pow_add];congr 1;omega] at low high
  have bp : 0<2^(a-8) := by positivity
  refine ⟨by rw [pref];exact (Nat.le_div_iff_mul_le bp).mpr low,
    by rw [pref];exact (Nat.div_lt_iff_lt_mul bp).mpr (by omega),?_⟩
  rw [endiveHigh,List.all_eq_true]
  intro i ii
  have hi := List.mem_range.mp ii
  have div : p/2^(8-i)=D/2^(a-i) := by
    rw [pref,Nat.div_div_eq_div_mul,←pow_add,show a-8+(8-i)=a-i by omega]
  have r := band.sum
  rw [show j=h+i+(a-i) by omega,pow_add] at r
  have fl := endive_floor band.pos r (by positivity)
  have cycle : 2^(h+i) ≡ 2^(i+1) [MOD 15] := by
    unfold Nat.ModEq
    rw [nerine_cycle (h+i),nerine_cycle (i+1),show (h+i)%4=(i+1)%4 by omega]
  rw [←fl,←div] at cycle
  rw [endive_diff cycle]
  exact endive_digit band.legal (a-i)

#print axioms endive_floor
#print axioms endive_high

end FiveSeedForest
