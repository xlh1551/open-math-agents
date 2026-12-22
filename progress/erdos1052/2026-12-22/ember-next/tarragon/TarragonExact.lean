import TarragonDivides

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem tarragon_exact (odd : Odd Q) (lp : 0<l) (base : Q∣2^l-1)
    (pp : p.Prime) (pq : p∣Q) (large : padicValNat p (2^l-1)≤n) :
    ∃ L F : ℕ, Q^n*F+1=2^L ∧ ¬p∣F := by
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
  refine ⟨l*T,F,by omega,?_⟩
  have hit := tarragon_lift pp (tarragon_odd odd pp pq) lp (pq.trans base) tp
  rw [eq,padicValNat.mul src fp,shape,padicValNat.mul zp.ne' tp.ne',padicValNat.prime_pow] at hit
  change z+padicValNat p T+padicValNat p F=z+padicValNat p T at hit
  intro no
  have := one_le_padicValNat_of_dvd fp no
  omega

#print axioms tarragon_exact

end FiveSeedForest
