import LarkspurBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_base (odd : Odd Q) (pq : p∣Q) :
    p∣2^Nat.totient Q-1 := by
  have lp := Nat.totient_pos.mpr odd.pos
  have hit := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have high := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  exact pq.trans ((Nat.modEq_iff_dvd' high.le).mp hit.symm)

theorem larkspur_lift (odd : Odd Q) (pp : p.Prime) (pq : p∣Q) :
    padicValNat p (2^Nat.totient Q-1) ≤
      padicValNat p (2^Nat.totient p-1)+padicValNat p (Nat.totient Q) := by
  have po := tarragon_odd odd pp pq
  have op := pp.odd_of_ne_two po
  have qp := Nat.totient_pos.mpr odd.pos
  have tp := Nat.totient_pos.mpr pp.pos
  have a := tarragon_lift pp po qp (larkspur_base odd pq) tp
  have b := tarragon_lift pp po tp (larkspur_base op (dvd_refl p)) qp
  rw [mul_comm (Nat.totient p)] at b
  omega

theorem larkspur_qpower (pp : p.Prime) (odd : Odd p) (R : ℕ) :
    R^padicValNat p (2^Nat.totient p-1) ≤ 2^(p+R) := by
  let _ : Fact p.Prime := ⟨pp⟩
  let z := padicValNat p (2^Nat.totient p-1)
  have bound : z≤p := (larkspur_valuation odd pp (dvd_refl p)).2
  have tp := Nat.totient_pos.mpr pp.pos
  have gt := one_lt_pow₀ (by decide : (1:ℕ)<2) tp.ne'
  have nz : 2^Nat.totient p-1≠0 := by omega
  have dv : p^z ∣ 2^Nat.totient p-1 := (padicValNat_dvd_iff_le nz).mpr le_rfl
  have base : p^z≤2^p := (Nat.le_of_dvd (by omega) dv).trans
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.totient_le _)))
  have over : R≤p*2^(R/p) := by
    have lo := (Nat.div_lt_iff_lt_mul pp.pos).mp (Nat.lt_succ_self (R/p))
    rw [mul_comm]
    exact lo.le.trans (Nat.mul_le_mul_right p (Nat.lt_two_pow_self (n:=R/p)))
  apply (Nat.pow_le_pow_left over z).trans
  rw [mul_pow,←pow_mul,pow_add]
  exact Nat.mul_le_mul base (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ bound).trans (Nat.div_mul_le_self _ _)))

#print axioms larkspur_base
#print axioms larkspur_lift
#print axioms larkspur_qpower

end FiveSeedForest
