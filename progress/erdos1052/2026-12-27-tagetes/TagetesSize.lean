import TagetesBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tgt_growth {J W L T : ℤ} (m : ℕ) (dp : 0<D) (td : T.natAbs≤D)
    (jw : J.natAbs≤D^3) (ww : W.natAbs≤D^3) (lw : L.natAbs≤6*D^3) :
    (sldForm m T J W L).natAbs≤4*D^2*(8*D^3)^m := by
  have jt : J.natAbs≤8*D^3 := by omega
  have lt : L.natAbs≤8*D^3 := by omega
  have tm : T.natAbs≤D^2 := td.trans (Nat.le_self_pow (by decide) _)
  have js : J.natAbs^m≤D^2*(8*D^3)^m :=
    (Nat.pow_le_pow_left jt m).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold sldForm
  apply (Int.natAbs_add_le _ _).trans
  apply (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg]
  apply (Nat.add_le_add (Nat.add_le_add js
    (Nat.mul_le_mul tm (sld_seq_bound m jw ww lw)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left td 2) (Nat.pow_le_pow_left lt m))).trans
  exact le_of_eq (by ring)

theorem tgt_coeff (i : ℕ) (em : Even m) (de : D=2^A) (ka : K≤A) (md : m≤D) (gd : g≤D)
    (zm : Z≤m) (ct : C*T^2≤2^(A+K)) (td : T≤D) (hd : H≤2^K)
    (mag : max a b<Z*2^K) : (tgtL m g C H T a b i).natAbs≤6*D^3 := by
  obtain ⟨_,_,fl,km⟩ := tgt_norm em
  have kd : 2^K≤D := by rw [de];exact Nat.pow_le_pow_right (by decide) ka
  have ind (l : ℕ) (le : l≤max a b) : tgtF m*g*l≤4*D^3 := by
    have hi := le.trans (mag.le.trans (Nat.mul_le_mul (zm.trans md) kd))
    apply (Nat.mul_le_mul (Nat.mul_le_mul (fl.trans (by decide : 2≤4)) gd) hi).trans
    exact le_of_eq (by ring)
  have d2 : 2^(A+K)≤D*D := by rw [pow_add];exact Nat.mul_le_mul de.ge kd
  have mc : tgtK m*C*T^2≤D^3 := by
    rw [mul_assoc]
    apply (Nat.mul_le_mul (km.trans md) (ct.trans d2)).trans
    exact le_of_eq (by ring)
  have mh : tgtK m*H*T≤D^3 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (km.trans md) (hd.trans kd)) td).trans
    exact le_of_eq (by ring)
  have := ind a (le_max_left _ _)
  have := ind b (le_max_right _ _)
  unfold tgtL tgtSign
  split <;> omega

theorem tgt_size (i j : ℕ) (em : Even m) (base : 7≤A) (ka : K≤A) (ml : 3≤m) (md : m≤2^A)
    (gd : g≤2^A) (zm : Z≤m) (ct : C*T^2≤2^(A+K)) (tp : 4≤T) (td : T≤2^A)
    (hd : H≤2^K) (mag : max a b<Z*2^K) : tgtDelta m g C H T a b i j<2^(5*m*A) := by
  let D := 2^A
  have kmd := (tgt_norm em).2.2.2.trans md
  have dp : 0<D := by unfold D;positivity
  have kd : 2^K≤D := Nat.pow_le_pow_right (by decide) ka
  have pt : 0<T := by omega
  have cd : C≤D*D := by
    apply (Nat.le_mul_of_pos_right C (show 0<T^2 by positivity)).trans
    apply ct.trans
    rw [pow_add]
    exact Nat.mul_le_mul (le_refl _) kd
  have jw : ((tgtK m*C:ℕ):ℤ).natAbs≤D^3 := by
    rw [Int.natAbs_natCast]
    apply (Nat.mul_le_mul kmd cd).trans
    change D*(D*D)≤D^3
    exact le_of_eq (by ring)
  have ww : ((tgtK m*H:ℕ):ℤ).natAbs≤D^3 := by
    rw [Int.natAbs_natCast]
    apply (Nat.mul_le_mul kmd (hd.trans kd)).trans
    change D*D≤D^3
    rw [←pow_two]
    exact Nat.pow_le_pow_right dp (by decide)
  have lw := tgt_coeff i em rfl ka md gd zm ct td hd mag
  exact lt_of_le_of_lt (tgt_growth m dp ((tgt_abs j T).le.trans td) jw ww lw) (sld_power base ml)

#print axioms tgt_growth
#print axioms tgt_coeff
#print axioms tgt_size

end FiveSeedForest
