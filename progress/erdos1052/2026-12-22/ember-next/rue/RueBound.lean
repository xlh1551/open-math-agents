import RueInverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_record (H : GingerRecord e d j h u g m q k) (path : QuillPath d)
    (res : e%6=1) (large : 56≤a) (cp : 1≤c) (small : c≤15)
    (form : e+c=2^a) (range : u=a+r) (lo : 47≤r) (hi : r+3≤a)
    (cl : c≤2^L) :
    33^(r+L)*((u+3)/2)≤33^(r+L)*(r+L)+2^23*40^(r+L) := by
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (hyssop_k H (by omega) small form range (by omega) hi)
  symm at eq
  have hit := rue_inverse H form range hi eq
  obtain ⟨low,high⟩ := rue_size H res large cp small form range lo hi eq
  have dp := H.witness.lower.big
  have kp := hyssop_even H
  have oq : Odd (c*k+3) := by
    apply Nat.odd_iff.mpr
    rw [Nat.add_mod,Nat.mul_mod,show k%2=0 by omega,mul_zero]
    decide
  have par : c%2=1 := by
    have : 2∣2^a := by exact pow_dvd_pow 2 (show 1≤a by omega)
    omega
  have one : c=1 → r%2=0 := by
    intro x
    have phase := hyssop_phase (by omega) (show e+1=2^a by omega) res
    have := H.witness.lower.split
    omega
  have base : c*k+3+(c*t-3)=c*2^r := by
    rw [←eq,mul_add]
    omega
  have no := rue_period (wattle_ivy H.witness.path) (by omega) hit oq base (by omega)
    (by omega) (by omega) cp small par one
  apply rue_bound path (by omega) no (by omega) _ hit
  have bound := Nat.mul_le_mul_right (2^r) cl
  rw [←pow_add,add_comm L] at bound
  omega

#print axioms rue_record

end FiveSeedForest
