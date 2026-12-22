import LarkspurCap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_valuation (odd : Odd Q) (pp : p.Prime) (pq : p∣Q) :
    1≤padicValNat p (2^Nat.totient Q-1) ∧ padicValNat p (2^Nat.totient Q-1)≤Q := by
  let _ : Fact p.Prime := ⟨pp⟩
  have hp := Nat.totient_pos.mpr odd.pos
  have gt := one_lt_pow₀ (by decide : (1:ℕ)<2) hp.ne'
  have nz : 2^Nat.totient Q-1≠0 := by omega
  have hit := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have dv := pq.trans ((Nat.modEq_iff_dvd' gt.le).mp hit.symm)
  refine ⟨one_le_padicValNat_of_dvd nz dv,?_⟩
  have h := (padicValNat_dvd_iff_le (p:=p) nz).mpr le_rfl
  have le := (Nat.pow_le_pow_left pp.two_le _).trans (Nat.le_of_dvd (by omega) h)
  exact ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le.trans (Nat.sub_le _ _))).trans (Nat.totient_le _)

theorem larkspur_power (odd : Odd Q) (pp : p.Prime) (pq : p∣Q)
    (pn : ¬(p:ℤ)∣P) (t : ℕ) : ¬(p:ℤ)∣P^2*2^t := by
  intro dvd
  have pi := Nat.prime_iff_prime_int.mp pp
  rcases pi.dvd_mul.mp dvd with first|last
  · exact pn (pi.dvd_of_dvd_pow first)
  have d : p∣2 := by exact_mod_cast pi.dvd_of_dvd_pow last
  exact tarragon_odd odd pp pq ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)

#print axioms larkspur_valuation
#print axioms larkspur_power

end FiveSeedForest
