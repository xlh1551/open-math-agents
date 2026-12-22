import BalsamGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {D q C Z M : ℤ}

theorem bm_root (base : CrocusBase j l c L D q C)
    (large : c+8≤R) (time : 4*R≤T) (size : 6*T≤L) (pos : k=a+L)
    (zs : |Z|≤2^(a+T+R-c-4)) (zd : (2:ℤ)^a ∣ Z) (zn : Z≠0)
    (mz : (2:ℤ)^k ∣ M)
    (small : |Z*(2^(l+1)*D+q)-M|≤2^(k-2*T+R+2)) : False := by
  let A := 2^(l+1)*D+q
  let Δ := q^2-4*(2^l*C)
  have odd := base.oq
  have dn : Δ≠0 := by
    have sq := Int.mul_emod q q 2
    rw [odd,←pow_two] at sq
    unfold Δ
    omega
  have root : (Z*A)^2=Z^2*(Δ+2^(j+l+2)*q) := by
    rw [mul_pow]
    congr 1
    unfold A Δ
    simp only [pow_add]
    linear_combination (4*2^l)*base.main
  have cap : |Δ|≤2^(c+3) := by
    have h := crocus_prod (by decide : |(4:ℤ)|≤2^2) base.prod
    rw [←abs_neg (4*(2^l*C))] at h
    unfold Δ
    rw [sub_eq_add_neg]
    exact (crocus_sum base.qs h).trans (crocus_pow (by omega))
  have pd : 0<D := lt_of_lt_of_le (by positivity) base.low
  have smallD : |D|≤2^(L+2) := by rw [abs_of_pos pd];exact base.cap
  have ll := base.left
  have up : |Z*A|≤2^(k+T+R) := by
    have power : |(2:ℤ)^(l+1)|≤2^(l+1) := (abs_of_pos (by positivity)).le
    exact (crocus_prod zs (crocus_sum (crocus_prod power smallD) base.small)).trans
      (crocus_pow (by omega))
  have low : (2:ℤ)^k≤|Z*A| := by
    have one : (1:ℤ)≤2^(l+1) := one_le_pow₀ (by decide)
    have aq := base.qp
    have le : (2:ℤ)^L≤A := base.low.trans ((le_mul_of_one_le_left pd.le one).trans
      (le_add_of_nonneg_right aq))
    rw [pos,pow_add,abs_mul]
    exact mul_le_mul (crocus_le zd zn) (le.trans (le_abs_self _)) (by positivity) (abs_nonneg _)
  exact bm_impossible large time size pos base.width low up small mz (dvd_mul_of_dvd_left zd _)
    (zs.trans (crocus_pow (by omega))) zd zn dn cap root

#print axioms bm_root

end FiveSeedForest
