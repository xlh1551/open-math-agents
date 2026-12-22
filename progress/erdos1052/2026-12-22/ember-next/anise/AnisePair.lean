import AniseDivisors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_quotient (ha : a∈zephyrDivisors X g) (dvd : k∣a) :
    a/k∈zephyrDivisors X g := by
  obtain ⟨lo,sq,co⟩ := mem_filter.mp ha
  have ad : a/k∣a := ⟨k,(Nat.div_mul_cancel dvd).symm⟩
  have sa := sq.squarefree_of_dvd ad
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero sa.ne_zero,
    (Nat.div_le_self _ _).trans (mem_Icc.mp lo).2⟩,sa,co.of_dvd_left ad⟩

theorem anise_ordered (ha : a∈zephyrDivisors X g) (hb : b∈zephyrDivisors X g) :
    ∃ k∈Icc 1 X,∃ d∈zephyrDivisors (X^2) g,∃ x∈d.divisors,
      (k*x,k*(d/x))=(a,b) := by
  let k := Nat.gcd a b
  let x := a/k
  let y := b/k
  obtain ⟨ap,ale⟩ := mem_Icc.mp (mem_filter.mp ha).1
  have ka : k∣a := Nat.gcd_dvd_left _ _
  have kb : k∣b := Nat.gcd_dvd_right _ _
  have kp : 0<k := Nat.gcd_pos_of_pos_left _ ap
  obtain ⟨xl,xs,xc⟩ := mem_filter.mp (anise_quotient ha ka)
  obtain ⟨yl,ys,yc⟩ := mem_filter.mp (anise_quotient hb kb)
  have dx : Squarefree (x*y) :=
    Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_div_gcd_div_gcd kp,xs,ys⟩
  have dle : x*y≤X^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (mem_Icc.mp xl).2 (mem_Icc.mp yl).2
  refine ⟨k,mem_Icc.mpr ⟨kp,(Nat.le_of_dvd ap ka).trans ale⟩,
    x*y,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero dx.ne_zero,dle⟩,dx,xc.mul_left yc⟩,
    x,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,dx.ne_zero⟩,?_⟩
  have xp : 0<x := (mem_Icc.mp xl).1
  rw [Nat.mul_div_cancel_left _ xp]
  exact Prod.ext (Nat.mul_div_cancel' ka) (Nat.mul_div_cancel' kb)

#print axioms anise_quotient
#print axioms anise_ordered

end FiveSeedForest
