import HibiscusLarge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_arithmetic (H : NettleUpper e d f a j h q)
    (odd : Odd e) (res : d%3=1) (high : 3≤h) (oh : Odd h)
    (wide : 2*h+2≤j) (ap : 2≤a) (ha : h≤a+1)
    (eq : f=2^a+x) (pos : 0<x) (od : Odd x) (cap : x<2^(a+2-h))
    (gap : j=a+u) (pair : 3*h≤j+4) (sharp : 5≤h → 3*h≤j+3)
    (height : 4*h≤e+1) (old : u^2<(2*e-u)*(e+6-4*h)) :
    u^2<(2*e-u)*(e+4-4*h) := by
  have split := H.split
  have par := Nat.odd_iff.mp odd
  have ou : u%2=1 := by omega
  have eh : e=2*a+u := by omega
  have scale : 2*e-u=4*a+u := by omega
  rw [scale,show e+6-4*h=2*a+u+4-4*h+2 by omega] at old
  rw [scale,eh]
  by_contra! bad
  obtain ⟨ub,loss,same⟩ := hibiscus_height ap ha (by omega) bad old
  have top : u<4*a := by omega
  have four : a<u → u<2*a → a≤4*(a+2-h) :=
    fun _ _ => hibiscus_fourth H eq pos cap (by omega) (by omega)
  have five : 2*a<u → u≤3*a → a<5*(a+2-h) :=
    fun _ _ => hibiscus_fifth H odd res eq pos od cap (by omega) (by omega)
  have six : 3*a<u → a≤6*(a+2-h) :=
    fun _ => hibiscus_sixth H eq pos cap (by omega) (by omega)
  have large := hibiscus_large ha ou (by omega) loss four five six
  have dv : 2^a+x∣2^(2*a+u)+1 := by rw [←eq,←eh,←H.df];exact dvd_mul_left _ _
  have band := fun (au : a<u) (near : 2*(u-a)≤a) =>
    (hibiscus_band pos cap (by omega : 0<u-a) near
      (by rw [show 3*a+(u-a)=2*a+u by omega];exact dv)).2
  have bound : a≤308 := by
    by_cases low : a≤44
    · omega
    obtain ⟨au,near⟩ := large (by omega)
    exact hibiscus_small ap ha au near loss (band au near).1
  have test : HibiscusCheck a u h :=
    ⟨ap,high,ha,Nat.odd_iff.mp oh,ou,by omega,by omega,by omega,
      by rw [←gap];exact sharp,bad,old,four,five,six,band⟩
  exact hibiscus_finite ap bound top large same test od cap dv

#print axioms hibiscus_arithmetic

end FiveSeedForest
