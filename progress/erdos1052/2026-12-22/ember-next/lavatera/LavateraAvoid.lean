import LavateraDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lav_nopow (pr : p.Prime) (oddp : p≠2) (i : ℕ) : ¬p∣2^i := by
  intro dv
  exact oddp ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))

theorem lav_avoid (H : DorRun e d u g m t f x q a) (pr : p.Prime)
    (oddp : p≠2) (small : p≤13) (n9 : ¬p∣9) (dvd : p∣143) (i : ℕ) :
    (¬p∣2^i-((d-1)/2^u)%2^i) ∧
    ¬p∣(2^i-1-(d-1)%2^i)*(9*2^(t-3))+(2^(e%60)+1) := by
  obtain ⟨dv,phase⟩ := lav_both H
  have ht := (dor_wei_phase H).1
  have low := H.main.main.high
  have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4≤bayHeight d)
  have size : p<2^bayHeight d-1 := by omega
  have pos : 0<(2:ℕ)^i := by positivity
  constructor
  · intro div
    have total := dvd_add (dvd.trans dv) div
    have mod := Nat.mod_add_div ((d-1)/2^u) (2^i)
    have lt := Nat.mod_lt ((d-1)/2^u) pos
    rw [show (d-1)/2^u+(2^i-((d-1)/2^u)%2^i)=2^i*(((d-1)/2^u)/2^i+1) by
      rw [Nat.mul_succ];omega] at total
    exact saffron_tail H.bad pr oddp size u i ((pr.dvd_mul.mp total).resolve_left (lav_nopow pr oddp i))
  intro div
  have cyc := wei_reduce (by decide +kernel : 2^60 ≡ 1 [MOD 143]) (rfl : e%60=e%60)
  have eq := ((phase.trans (cyc.add_right 1)).of_dvd dvd).add_left
    ((2^i-1-(d-1)%2^i)*(9*2^(t-3)))
  have big := H.main.main.big
  have mod := Nat.mod_add_div (d-1) (2^i)
  have lt := Nat.mod_lt (d-1) pos
  have hit := Nat.modEq_zero_iff_dvd.mp (eq.trans div.modEq_zero_nat)
  rw [←add_mul,show 2^i-1-(d-1)%2^i+d=2^i*((d-1)/2^i+1) by rw [Nat.mul_succ];omega] at hit
  have no : ¬p∣9*2^(t-3) := fun h => (pr.dvd_mul.mp h).elim n9 (lav_nopow pr oddp _)
  have left := (pr.dvd_mul.mp hit).resolve_right no
  exact saffron_avoid H.bad pr oddp size i ((pr.dvd_mul.mp left).resolve_left (lav_nopow pr oddp i))

#print axioms lav_nopow
#print axioms lav_avoid

end FiveSeedForest
