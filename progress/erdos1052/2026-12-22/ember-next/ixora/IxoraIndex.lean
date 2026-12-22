import IxoraEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem ixora_index (H : HeatherRecord e d j h u v m q k r)
    (exactk : c*k=2*r.natAbs^2) (res : e ≡ c [MOD 2^w]) (wide : w=(Nat.log 2 e+1)/2)
    (qp : 1<q) (cp : 0<c) (big : 8224≤Nat.log 2 e) :
    ∃ i z, q=1+2^i*z ∧ z%2=1 ∧ z<2^i ∧ 244≤ i ∧ i+7≤u ∧ u≤2*i+15 := by
  have deep := ixora_deep H exactk res wide qp
  obtain ⟨cap,top⟩ := ixora_gap H cp exactk
  obtain ⟨i,z,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : q-1≠0)
  have oz := Nat.odd_iff.mp odd
  have pos : 0<2^i := by positivity
  have high : w+1≤ i := by
    by_contra! low
    have miss := (pow_dvd_pow 2 (show i+1≤w+1 by omega)).trans deep
    rw [pow_succ,eq] at miss
    have := Nat.dvd_of_mul_dvd_mul_left pos miss
    omega
  have bound : i+7≤u := by
    have := Nat.le_mul_of_pos_right (2^i) (show 0<z by omega)
    have := H.small
    have aux : 2^(i+7)<2^u := by rw [pow_add];omega
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp aux).le
  refine ⟨i,z,by omega,oz,?_,by omega,bound,by omega⟩
  apply lt_of_mul_lt_mul_left _ pos.le
  have aux := H.upper.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show m≤ i+i by omega))
  rw [pow_add] at aux
  omega

theorem ixora_root (H : HeatherRecord e d j h u v m q k r)
    (qv : q=1+2^i*z) (gap : i+7≤u) :
    d ≡ 1 [MOD 2^i] ∧ ∃ Y, Ivy Y ∧ d=1+2^i*Y := by
  have prod := (iris_inverse H.lower).of_dvd (pow_dvd_pow 2 (show i≤u by omega))
  have qm : q ≡ 1 [MOD 2^i] := by
    rw [qv,add_comm]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
  have dm := (qm.symm.mul_right d).trans prod
  rw [one_mul] at dm
  have big := H.lower.big
  obtain ⟨Y,eq⟩ := (Nat.modEq_iff_dvd' big.le).mp dm.symm
  refine ⟨dm,Y,?_,by omega⟩
  have legal := H.legal
  rw [eq] at legal
  clear eq dm qm prod qv gap
  induction i with
  | zero => simpa using legal
  | succ i ih =>
    rw [pow_succ',mul_assoc] at legal
    exact ih (by simpa using yucca_even legal (by omega))

#print axioms ixora_index
#print axioms ixora_root

end FiveSeedForest
