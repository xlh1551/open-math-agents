import GardeniaWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_initial (big : 1<q) (below : f<2^a) (eq : 2^u*elmDistance f (2^a)^2+1=f*q) :
    ∃x : ℤ, 0<x ∧ RoseState u q a x (-1) ∧ x.natAbs=elmDistance f (2^a) := by
  let x : ℤ := ((2^a:ℕ):ℤ)-f
  have ab : x.natAbs=elmDistance f (2^a) := by unfold x elmDistance;omega
  have cast := congrArg (Nat.cast : ℕ → ℤ) eq
  rw [Nat.cast_add,Nat.cast_mul,←ab,Nat.cast_pow,Nat.cast_pow,Int.natCast_natAbs,sq_abs,
    Nat.cast_one,Nat.cast_mul] at cast
  push_cast at cast
  have no : ¬(q:ℤ)∣1 := fun dv => by have := Int.le_of_dvd (by decide : (0:ℤ)<1) dv;omega
  refine ⟨x,by unfold x;omega,⟨?_,?_,by exact ⟨-1,by decide⟩,?_⟩,ab⟩
  · intro dv
    have l := dvd_mul_of_dvd_right (dvd_pow dv (by decide : (2:ℕ)≠0)) ((2:ℤ)^u)
    apply no
    apply (dvd_add_right l).mp
    rw [cast]
    exact dvd_mul_left _ _
  · exact fun hn => no (dvd_neg.mp hn)
  have xx : x+f=(2:ℤ)^a := by unfold x;push_cast;ring
  linear_combination cast+(q:ℤ)*xx

theorem gardenia_cap (H : PeonyLower e d j h u q) (odd : Odd e)
    (sharp : 2^j-d<2^(j-h+1)) (kg : 2*k=u+g) (bg : 4*(j-h+1)+u=2*j+g)
    (gu : g<u) : q<2^k := by
  have parity := Nat.odd_iff.mp odd
  have split := H.split
  have lt := H.below
  have eq : 2^u*elmDistance d (2^j)^2+1=d*q := by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega]
    exact H.first
  have pos := Nat.odd_iff.mp (acacia_odd eq (by omega))
  have le : 2^k≤2*2^u := by rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
  have step : 2^u*(2^(j-h+1))^2≤2^k*2^j := by
    rw [←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have slack := (fern_slack sharp (by positivity : 0<2^u) le).trans step
  rw [H.first] at slack
  have sub : q≤2^k := by
    apply Nat.le_of_mul_le_mul_left _ (by have := H.big;omega : 0<d)
    have link : 2^k*2^j=2^k*(2^j-d)+d*2^k := by
      rw [mul_comm d,←mul_add,Nat.sub_add_cancel lt.le]
    omega
  have := dvd_pow_self 2 (by omega : k≠0)
  omega

#print axioms gardenia_initial
#print axioms gardenia_cap

end FiveSeedForest
