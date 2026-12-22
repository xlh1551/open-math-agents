import YaconSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Z N A Δ q : ℤ}

theorem ya_order (za : Z≠0) (oa : GalVal 0 A) (oq : GalVal 0 q)
    (root : A^2=Δ+2^(j+l+2)*q) (square : N^2=Z^2*Δ)
    (dv : (2:ℤ)^H ∣ Z) (zs : |Z|≤2^(H+T+R)) (le : R+1<2*T)
    (close : (2:ℤ)^(H+3*T) ∣ Z*A-N) :
    (2:ℤ)^(H+j+l+1) ≤ |Z*A-N| := by
  obtain ⟨v,hv⟩ := gal_exists za
  have ge : H≤v := by
    by_contra! lt
    exact gal_not_zero hv ((pow_dvd_pow (2:ℤ) lt).trans dv).modEq_zero_int
  have bound := crocus_log (Int.modEq_zero_iff_dvd.mp (gal_zero hv le_rfl)) za
    (b:=0) (a:=H+T+R) (by simpa using zs)
  have hY : GalVal v (Z*A) := by simpa using gal_mul hv oa
  have eq : Z*A+N ≡ 2^1*(Z*A) [ZMOD 2^(H+3*T)] := by
    apply Int.modEq_iff_dvd.mpr
    rwa [show (2:ℤ)^1*(Z*A)-(Z*A+N)=Z*A-N by ring]
  have plus := gal_down (gal_scale hY 1) eq (by omega)
  have prod := gal_mul (gal_mul hv hv) (gal_scale_unit oq (j+l+2))
  rw [show Z*Z*(2^(j+l+2)*q)=(Z*A+N)*(Z*A-N) by
    linear_combination square - Z^2*root] at prod
  obtain ⟨_,minus⟩ := gal_cancel prod plus
  exact crocus_le (Int.modEq_zero_iff_dvd.mp (gal_zero minus (by omega))) (gal_ne minus)

theorem ya_discriminant {D Y : ℤ} (base : CrocusBase j l c L D q Y) (jl : L≤j)
    (big : c+8≤R) (le : 4*R≤T) (hl : 6*T≤L)
    (za : Z≠0) (dv : (2:ℤ)^H ∣ Z) (zs : |Z|≤2^(H+T+R)) (ns : |N|≤2^(H+T+R))
    (close : (2:ℤ)^(H+3*T) ∣ Z*(2^(l+1)*D+q)-N) : False := by
  let A := 2^(l+1)*D+q
  let Δ := q^2-4*(2^l*Y)
  have oq : GalVal 0 q := by
    change q%2=1%2
    exact base.oq
  have oa : GalVal 0 A := by
    have h : A ≡ q [ZMOD 2^1] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show q-A= -(2^(l+1)*D) by unfold A;ring]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    exact gal_down oq h (by decide)
  have root : A^2=Δ+2^(j+l+2)*q := by
    unfold A Δ
    simp only [pow_add]
    linear_combination (4*2^l)*base.main
  have cap : |Δ|≤2^(R+3) := by
    have four : |(4:ℤ)|≤2^2 := by decide
    have h := crocus_prod four base.prod
    rw [←abs_neg (4*(2^l*Y))] at h
    unfold Δ
    rw [sub_eq_add_neg]
    exact (crocus_sum base.qs h).trans (crocus_pow (by omega))
  have square := ya_square (by omega) le (by omega) root cap zs ns dv close
  have lower := ya_order za oa oq root square dv zs (by omega) close
  have pd : 0<D := lt_of_lt_of_le (by positivity) base.low
  have size : |D|≤2^(L+2) := by rw [abs_of_pos pd];exact base.cap
  have pow : |(2:ℤ)^(l+1)|≤2^(l+1) := (abs_of_pos (by positivity)).le
  have est := crocus_prod zs (crocus_sum (crocus_prod pow size) base.small)
  rw [←abs_neg N] at ns
  have bd := crocus_sum est ns
  rw [←sub_eq_add_neg] at bd
  have width := base.width
  exact (not_lt_of_ge (lower.trans bd)) (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (by omega))

#print axioms ya_order
#print axioms ya_discriminant

end FiveSeedForest
