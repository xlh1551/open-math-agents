import AcaciaPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acacia_offset (other : 1<f) (lt : a<c)
    (ex : d+2^(c-a)*f=2*2^c+q) (eq : 2^(c-a)*elmDistance f (2^a)^2+1=f*q) :
    2^(c-a)≤elmDistance d (2^c)+q := by
  have step : 2^(c-a)*2^a=2^c := by rw [←pow_add,Nat.sub_add_cancel lt.le]
  have ne : f≠2^a := by
    intro h
    rw [show elmDistance f (2^a)=0 by unfold elmDistance;omega] at eq
    norm_num at eq
    have := Nat.le_of_dvd (by decide : 0<1) (show f∣1 from ⟨q,eq⟩)
    omega
  unfold elmDistance
  rcases lt_or_gt_of_ne ne with h|h
  · have cap := Nat.mul_le_mul_left (2^(c-a)) (show f+1≤2^a by omega)
    rw [mul_add,mul_one,step] at cap
    omega
  have cap := Nat.mul_le_mul_left (2^(c-a)) (show 2^a+1≤f by omega)
  rw [mul_add,mul_one,step] at cap
  omega

theorem acacia_upper (lt : a<c) (other : 1<f) (near : 2^c<2*d)
    (pos : 1≤elmDistance d (2^c)) (ex : d+2^(c-a)*f=2*2^c+q)
    (one : elmDistance d (2^c)^2+2^(c-a)=d*q)
    (two : 2^(c-a)*elmDistance f (2^a)^2+1=f*q) :
    2^c*q≤4*elmDistance d (2^c)^2 := by
  let D := elmDistance d (2^c)
  change D^2+2^(c-a)=d*q at one
  change 1≤D at pos
  have off : 2^(c-a)≤D+q := acacia_offset other lt ex two
  have ltD : D+1≤d := by unfold D elmDistance;have := (show 0<2^c by positivity);omega
  have t := Nat.mul_le_mul_right q ltD
  have le : q≤D+1 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [t,off,one]
  have cap : q≤D := by
    have ev := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : c-a≠0)) f
    have even := dvd_pow_self 2 (by omega : c≠0)
    have := Nat.odd_iff.mp (acacia_odd two (by omega))
    unfold D elmDistance at le ⊢
    omega
  have x : 2^c≤d+D := by unfold D elmDistance;omega
  change 2^c*q≤4*D^2
  nlinarith only [Nat.mul_le_mul_right q x,Nat.mul_le_mul_left D cap,one,off,cap,
    show D≤D^2 by nlinarith only [pos]]

theorem acacia_up_fourth (high : 2^c*q≤4*D^2) (bound : 2^u≤2*q^2)
    (step : 2*c=e+u) : 2^(4*c)≤32*2^e*D^4 := by
  have h := Nat.mul_le_mul_left (2^(2*c)) bound
  rw [←pow_add,show 2*c+u=4*c-e by omega] at h
  calc
    _ = 2^e*2^(4*c-e) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    _ ≤ 2^e*(2^(2*c)*(2*q^2)) := Nat.mul_le_mul_left _ h
    _ = 2^e*2*(2^c*q)^2 := by rw [mul_comm 2 c,pow_mul];ring
    _ ≤ 2^e*2*(4*D^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 2)
    _ = _ := by ring

theorem acacia_down_fourth (near : 2^a<2*f) (pos : 1≤D)
    (eq : 2^u*D^2+1=f*q) (bound : 2^u≤2*q^2) (step : e=2*a+u) :
    2^(4*a)≤32*2^e*D^4 := by
  have one : 0<2^u*D^2 := by positivity
  have high : 2^a*q≤4*2^u*D^2 := by
    have h := Nat.mul_le_mul_right q near.le
    rw [mul_assoc 2 f] at h
    rw [mul_assoc 4]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^u)
  calc
    _ = (2^a)^2*2^u*(2^a)^2 := by rw [mul_comm 4 a,pow_mul];ring
    _ ≤ (2^a)^2*(2*q^2)*(2^a)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
    _ = 2*(2^a)^2*(2^a*q)^2 := by ring
    _ ≤ 2*(2^a)^2*(4*2^u*D^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 2)
    _ = _ := by rw [step,pow_add,mul_comm 2 a,pow_mul];ring

#print axioms acacia_offset
#print axioms acacia_upper
#print axioms acacia_up_fourth
#print axioms acacia_down_fourth

end FiveSeedForest
