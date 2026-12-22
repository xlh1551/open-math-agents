import LarkspurWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_exact (odd : Odd Q) (lp : 0<l) (base : Q∣2^l-1)
    (pp : p.Prime) (pq : p∣Q) (large : padicValNat p (2^l-1)≤n) :
    ∃ L F : ℕ, Q^n*F+1=2^L ∧ L≤l*Q^n ∧ ¬p∣F := by
  let _ : Fact p.Prime := ⟨pp⟩
  let z := padicValNat p (2^l-1)
  have src : Q^n≠0 := pow_ne_zero _ odd.pos.ne'
  have x0 : 2^l-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) lp.ne')
  have zd : p^z∣2^l-1 := (padicValNat_dvd_iff_le x0).mpr le_rfl
  have zp : 0<p^z := pow_pos pp.pos _
  have pd : p^n∣Q^n := by
    obtain ⟨q,x⟩ := pq
    rw [x,mul_pow]
    exact dvd_mul_right _ _
  obtain ⟨T,shape⟩ := (pow_dvd_pow p (show z≤n from large)).trans pd
  have tp : 0<T := by by_contra! h;rw [show T=0 by omega,mul_zero] at shape;exact src shape
  obtain ⟨F,eq⟩ := tarragon_divides odd lp base shape zp tp zd
  have yl := one_lt_pow₀ (by decide : (1:ℕ)<2) (Nat.mul_pos lp tp).ne'
  have fp : F≠0 := by intro h;rw [h,mul_zero] at eq;omega
  have sb : T≤Q^n := by rw [shape];exact Nat.le_mul_of_pos_left _ zp
  refine ⟨l*T,F,by omega,Nat.mul_le_mul_left l sb,?_⟩
  have hit := tarragon_lift pp (tarragon_odd odd pp pq) lp (pq.trans base) tp
  rw [eq,padicValNat.mul src fp,shape,padicValNat.mul zp.ne' tp.ne',padicValNat.prime_pow] at hit
  change z+padicValNat p T+padicValNat p F=z+padicValNat p T at hit
  intro no
  have := one_le_padicValNat_of_dvd fp no
  omega
theorem larkspur_period (odd : Odd Q) (pp : p.Prime) (pq : p∣Q)
    (large : padicValNat p (2^Nat.totient Q-1)≤n+1) :
    ∃ L F : ℕ, Q^(n+1)*F+1=2^L ∧ L≤Q^(n+2) ∧ ¬p∣F := by
  have lp := Nat.totient_pos.mpr odd.pos
  have hit := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have high := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  obtain ⟨L,F,eq,le,no⟩ := larkspur_exact odd lp ((Nat.modEq_iff_dvd' high.le).mp hit.symm) pp pq large
  refine ⟨L,F,eq,le.trans ?_,no⟩
  rw [pow_succ' Q (n+1)]
  exact Nat.mul_le_mul_right _ (Nat.totient_le _)

#print axioms larkspur_exact
#print axioms larkspur_period

end FiveSeedForest
