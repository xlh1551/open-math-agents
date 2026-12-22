import AniseGaps

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_cutoff (high : 288≤t) (eq : r=t/9) (low : 2^t≤N) :
    r^2 * (128*((2^r)^2)^4*t)≤N := by
  have lower : 32≤r := by omega
  have upper : t≤16*25*(r+1) := by omega
  rw [←pow_mul,←pow_mul,show r*(2*4)=8*r by omega]
  calc
    _ ≤ (r+1)^2*(128*2^(8*r)*(16*25*(r+1))) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.mul_le_mul_left _ upper)
    _ = 128*16*25*(r+1)^3*2^(8*r) := by ring
    _ ≤ 2^r*2^(8*r) := Nat.mul_le_mul_right _ (umber_growth lower)
    _ ≤ 2^t := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N := low

theorem anise_parameters (high : 288≤t) (eq : r=t/9) (low : 2^t≤N)
    (hd : D=(2^r)^2) : 256≤D ∧ D^4≤N := by
  subst D
  constructor
  · exact le_trans (show 256≤(2^4)^2 by decide)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 2)
  rw [←pow_mul,←pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by omega : r*(2*4)≤t)).trans low

theorem anise_large (big : 256≤D) (hg : g∈zephyrGaps Z) (cap : 2*Z≤t) :
    4*D+g≤128*D^4*t ∧ 256*D^4*g≤128*D^4*t := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hg).1
  have le : 256*D^4*g≤128*D^4*t := by
    rw [show 256*D^4*g=128*D^4*(2*g) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have dp := Nat.le_self_pow (by decide : 4≠0) D
  have dl := Nat.le_mul_of_pos_right (D^4) (by omega : 0<g)
  have gl := Nat.le_mul_of_pos_left g (by omega : 0<D^4)
  rw [mul_assoc 256] at le
  exact ⟨by omega,by rw [mul_assoc 256];exact le⟩

#print axioms anise_cutoff
#print axioms anise_parameters
#print axioms anise_large

end FiveSeedForest
