import KaleJoin

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kale_cut {Z : ℤ} (base : R=2^t) (deep : 8≤t) (room : t+9≤m)
    (hit : (d:ℤ) ≡ Z [ZMOD 2^m]) :
    R=256*2^(t-8) ∧ (d:ℤ) ≡ Z [ZMOD ((2^(t-8):ℕ):ℤ)*131072] := by
  constructor
  · rw [base,show (256:ℕ)=2^8 by decide,←pow_add,Nat.add_sub_of_le deep]
  apply hit.of_dvd
  rw [Int.natCast_pow,Nat.cast_ofNat,show (131072:ℤ)=2^17 by decide,←pow_add]
  exact pow_dvd_pow _ (by omega)

theorem kale_sign_of_abs (P : ℤ) : ∃ a : Bool, kaleSign a P=P.natAbs := by
  by_cases h : 0≤P
  · exact ⟨false,by simp only [kaleSign,Bool.false_eq_true,if_false];omega⟩
  exact ⟨true,by simp only [kaleSign,if_true];omega⟩

theorem kale_grid {P X T : ℤ}
    (dp : 0<d) (ok : Ivy (d-1))
    (lo : 2^h≤P.natAbs) (hi : P.natAbs<2^(h+1))
    (vp : 39≤u) (sq : w+w=u+3) (sm : 256*q<2^u)
    (xv : X.natAbs=2^w) (link : T=P*((q:ℤ)+X)-1)
    (mu : m≤u) (room : u+w+4*h+9≤m+m)
    (md1 : (d:ℤ) ≡ kaleS1 P X [ZMOD 2^m])
    (md2 : (d:ℤ) ≡ kaleS2 P X ((2^u:ℕ):ℤ) T [ZMOD 2^(m+w)])
    (md3 : (d:ℤ) ≡ kaleS3 P X ((2^u:ℕ):ℤ) T [ZMOD 2^(m+m)]) : False := by
  have hi1 : (2:ℕ)^w*(2^h)^2=2^(w+2*h) := by rw [←pow_mul,mul_comm h,←pow_add]
  have hi2 : (2:ℕ)^u*(2^h)^3=2^(u+3*h) := by rw [←pow_mul,mul_comm h,←pow_add]
  have hi3 : (2:ℕ)^u*2^w*(2^h)^4=2^(u+w+4*h) := by rw [←pow_mul,mul_comm h,←pow_add,←pow_add]
  obtain ⟨id1,c1⟩ := kale_cut hi1 (by omega) (by omega : w+2*h+9≤m) md1
  obtain ⟨id2,c2⟩ := kale_cut hi2 (by omega) (by omega : u+3*h+9≤m+w) md2
  obtain ⟨id3,c3⟩ := kale_cut hi3 (by omega) room md3
  obtain ⟨a,ha⟩ := kale_sign_of_abs X
  obtain ⟨b,hb⟩ := kale_sign_of_abs P
  rw [xv] at ha
  have minv : (65536:ℕ)≤2^w := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤w)
  have vs : (2:ℕ)^w≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
  have eq : ((2:ℕ)^w)^2=8*2^u := by
    rw [pow_two,←pow_add,sq,pow_add,mul_comm]
    rfl
  rw [pow_succ,mul_comm] at hi
  exact kale_join dp ok (by positivity) lo hi minv vs eq sm ha hb link
    rfl rfl rfl id1 id2 id3 c1 c2 c3

#print axioms kale_cut
#print axioms kale_sign_of_abs
#print axioms kale_grid

end FiveSeedForest
