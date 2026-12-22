import AraliaRecover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aralia_square (H : AraliaData j u l f D R q) (split : j=u+(l+1+M)) :
    ∃δ : ℕ,0<δ ∧ δ≤2^(l+1) ∧ R^2+δ ≡ 2^(l+1)*R [MOD 2^(l+1+M)] := by
  have full := H.eq
  rw [add_assoc,split,pow_add 2 u,mul_left_comm q] at full
  have dv : 2^u∣q*D+1 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right (2^u) (D^2))).mpr
    rw [full];exact dvd_mul_right _ _
  obtain ⟨δ,hδ⟩ := dv
  rw [hδ,←mul_add] at full
  have hit := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^u) full
  have pos : 0<δ := by by_contra! no;rw [show δ=0 by omega,mul_zero] at hδ;omega
  have comp := H.comp
  have le : δ≤2^(l+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^u by positivity)
    have t := Nat.mul_le_mul (show q≤2^u by have := H.small;omega) (show D≤2^l by omega)
    rw [pow_succ,←mul_assoc]
    have p : 0<2^u*2^l := by positivity
    omega
  refine ⟨δ,pos,le,?_⟩
  have eq : R^2+δ+(2^l)^2=2^(l+1)*R+q*2^(l+1+M) := by
    rw [pow_succ 2 l,←comp]
    nlinarith only [hit]
  have hd : 2^(l+1+M)∣(2^l)^2 := by
    rw [←pow_mul]
    exact pow_dvd_pow _ (by have := H.width;omega)
  have zero : (2^l)^2 ≡ q*2^(l+1+M) [MOD 2^(l+1+M)] := by
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm
  exact zero.add_right_cancel (by rw [eq])

theorem aralia_extract (H : AraliaData j u l f D R q)
    (split : j=u+(l+1+M)) (pval : P+1=R%2^M)
    (S : ℕ) (le : S≤R^2) (eq : S+2^(l+1)*U=2^(l+1)*P) :
    xyrisBits U≤xyrisBits (R^2-S) := by
  obtain ⟨δ,dp,dc,square⟩ := aralia_square H split
  have lower : R%2^M ≡ R [MOD 2^M] := Nat.mod_mod _ _
  have scale : 2^(l+1)*R ≡ 2^(l+1)*(P+1) [MOD 2^(l+1+M)] := by
    rw [pval,pow_add 2 (l+1)]
    exact lower.symm.mul_left' _
  have w := square.trans scale
  rw [mul_add,mul_one,←eq] at w
  have transfer : R^2-S ≡ 2^(l+1)*U+(2^(l+1)-δ) [MOD 2^(l+1+M)] := by
    apply Nat.ModEq.add_right_cancel' (S+δ)
    rw [show R^2-S+(S+δ)=R^2+δ by omega,
      show 2^(l+1)*U+(2^(l+1)-δ)+(S+δ)=S+2^(l+1)*U+2^(l+1) by omega]
    exact w
  have mod : P+1<2^M := by rw [pval];exact Nat.mod_lt _ (by positivity)
  have bound : 2^(l+1)*U+(2^(l+1)-δ)<2^(l+1+M) := by
    have t := Nat.mul_le_mul_left (2^(l+1)) mod.le
    rw [mul_add,mul_one] at t
    rw [pow_add 2 (l+1)];omega
  have wt := aralia_mod (R^2-S) (l+1+M)
  unfold Nat.ModEq at transfer
  rw [transfer,Nat.mod_eq_of_lt bound,aralia_join _ (show 2^(l+1)-δ<2^(l+1) by omega)] at wt
  omega

#print axioms aralia_square
#print axioms aralia_extract

end FiveSeedForest
