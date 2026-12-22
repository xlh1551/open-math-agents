import DaffodilRecover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_copy (H : DaffodilData j u l f D R q B k) (large : 4*f+3<l)
    (split : j=u+(l+1+M)) :
    ∃δ : ℕ,0<δ ∧ δ≤2^(l+f+1) ∧ R^2+δ ≡ 2^(l+1)*R [MOD 2^(l+1+M)] := by
  obtain ⟨δ,pos,le,hit⟩ := daffodil_square H (by omega) split
  have comp := H.comp
  refine ⟨δ,pos,le,?_⟩
  have eq : R^2+δ+(2^l)^2=2^(l+1)*R+B*2^(l+1+M) := by
    rw [pow_succ 2 l,←comp]
    nlinarith only [hit]
  have hd : 2^(l+1+M)∣(2^l)^2 := by
    rw [←pow_mul]
    exact pow_dvd_pow _ (by have := H.width;omega)
  have zero : (2^l)^2 ≡ B*2^(l+1+M) [MOD 2^(l+1+M)] := by
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm
  exact zero.add_right_cancel (by rw [eq])

theorem daffodil_extract (H : DaffodilData j u l f D R q B k) (large : 4*f+3<l)
    (split : j=u+(l+1+M)) (pval : P+1=R%2^M)
    (S : ℕ) (le : S≤R^2) (eq : S+2^(l+1)*U=2^(l+1)*P) :
    xyrisBits U≤xyrisBits (R^2-S)+f := by
  obtain ⟨δ,dp,dc,square⟩ := daffodil_copy H large split
  have lower : R%2^M ≡ R [MOD 2^M] := Nat.mod_mod _ _
  have scale : 2^(l+1)*R ≡ 2^(l+1)*(P+1) [MOD 2^(l+1+M)] := by
    rw [pval,pow_add 2 (l+1)]
    exact lower.symm.mul_left' _
  have w := square.trans scale
  rw [mul_add,mul_one,←eq] at w
  have p : 0<2^(l+1) := by positivity
  have transfer : R^2-S+(δ-1) ≡ 2^(l+1)*U+(2^(l+1)-1) [MOD 2^(l+1+M)] := by
    apply Nat.ModEq.add_right_cancel' (S+1)
    rw [show R^2-S+(δ-1)+(S+1)=R^2+δ by omega,
      show 2^(l+1)*U+(2^(l+1)-1)+(S+1)=S+2^(l+1)*U+2^(l+1) by omega]
    exact w
  have mod : P+1<2^M := by rw [pval];exact Nat.mod_lt _ (by positivity)
  have bound : 2^(l+1)*U+(2^(l+1)-1)<2^(l+1+M) := by
    have t := Nat.mul_le_mul_left (2^(l+1)) mod.le
    rw [mul_add,mul_one] at t
    rw [pow_add 2 (l+1)];omega
  have wt := aralia_mod (R^2-S+(δ-1)) (l+1+M)
  unfold Nat.ModEq at transfer
  rw [transfer,Nat.mod_eq_of_lt bound,aralia_join _ (show 2^(l+1)-1<2^(l+1) by omega),
    aralia_ones] at wt
  have := xyris_upper (show δ-1<2^(l+f+1) by omega)
  have add := xyris_add (R^2-S) (δ-1)
  omega

#print axioms daffodil_copy
#print axioms daffodil_extract

end FiveSeedForest
