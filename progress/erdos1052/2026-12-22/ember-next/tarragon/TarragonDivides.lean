import TarragonLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem tarragon_divides (odd : Odd Q) (lp : 0<l) (base : Q∣2^l-1)
    (shape : Q^n=A*T) (ap : 0<A) (tp : 0<T) (dv : A∣2^l-1) :
    Q^n∣2^(l*T)-1 := by
  have src : Q^n≠0 := pow_ne_zero _ odd.pos.ne'
  have x0 : 2^l-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) lp.ne')
  have y0 : 2^(l*T)-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) (Nat.mul_pos lp tp).ne')
  have first := (Nat.factorization_le_iff_dvd ap.ne' x0).mpr dv
  apply (Nat.factorization_le_iff_dvd src y0).mp
  intro r
  by_cases pr : r.Prime
  · by_cases hit : r∣Q^n
    · let _ : Fact r.Prime := ⟨pr⟩
      have qr := pr.dvd_of_dvd_pow hit
      have aux := first r
      rw [Nat.factorization_def _ pr,Nat.factorization_def _ pr] at aux
      rw [Nat.factorization_def _ pr,Nat.factorization_def _ pr,
        tarragon_lift pr (tarragon_odd odd pr qr) lp (qr.trans base) tp,shape,
        padicValNat.mul ap.ne' tp.ne']
      exact Nat.add_le_add_right aux _
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

#print axioms tarragon_divides

end FiveSeedForest
