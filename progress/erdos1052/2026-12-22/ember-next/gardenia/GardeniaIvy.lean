import GardeniaLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_exponent (H : PeonyLower e d j h u q) (res : d%8=1)
    (bd : (2^j-d)*2^i≤2^j) : i<h := by
  have hj := H.ha
  have ht := H.high
  have lt := H.below
  by_contra! no
  have le : 2^j-d≤2^(j-h) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<2^h by positivity)
    rw [←pow_add,Nat.sub_add_cancel hj]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) no)).trans bd
  have := H.low
  have dv : 8∣2^j := pow_dvd_pow 2 (by omega : 3≤j)
  by_cases ze : j-h=0
  · rw [ze,pow_zero] at le
    omega
  have := dvd_pow_self 2 ze
  omega

theorem gardenia_ivy (legal : Ivy (d-1)) (big : 1<d) (odd : Odd e)
    (dvd : d∣2^e+1) (split : e=2*j+u) (bd : elmDistance d (2^j)*2^i≤2^j) :
    4*i<e ∧ u^2<(2*e-u)*(e-4*i) := by
  obtain ⟨res,_,large⟩ := fern_ivy legal big odd dvd
  have up : 0<u := by have := Nat.odd_iff.mp odd;omega
  have lim : elmDistance d (2^j)≤2^j :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0<2^i)).trans bd
  have j6 : 6≤j := by
    by_contra! low
    have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤5)
    unfold elmDistance at lim
    omega
  by_cases easy : 2*i≤j
  · exact ⟨by omega,gardenia_easy up (by omega) (by omega)⟩
  have cap := (Nat.mul_le_mul_left (elmDistance d (2^j))
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4 ≤ i))).trans bd
  have close : 4*elmDistance d (2^j)<d := by unfold elmDistance at cap ⊢;omega
  have below := fern_below legal (by omega) close res
  have delta : elmDistance d (2^j)=2^j-d := by unfold elmDistance;omega
  obtain ⟨q,eq⟩ := peony_order below.le dvd split
  obtain ⟨h,H,near⟩ := fern_decode big dvd split (q:=q) (by rw [delta];exact eq) below close
  rw [delta] at bd
  have := gardenia_exponent H res bd
  have := fern_lower H odd res near
  exact ⟨by omega,(gardenia_lower H odd legal near).trans_le (Nat.mul_le_mul_left _ (by omega))⟩

#print axioms gardenia_exponent
#print axioms gardenia_ivy

end FiveSeedForest
