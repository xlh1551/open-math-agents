import Aster53Index

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s t k j : ℕ} {S : Finset ℕ}

/-- Among the successive prime-power indices only the dyadic
factor can be even. -/
theorem axp_odd (hs : 1 < s) (base : s%2 = 1) (pr : k.Prime)
    (odd : ¬2 ∣ k) (lo : 1 ≤ t) (j : ℕ) :
    ¬2 ∣ acnValue s (2^(t+1)*k^(j+1)) := by
  have even : 2 ∣ (s^(2^t))^(k^j)+1 := by
    have rem : (s^(2^t))^(k^j)%2 = 1 := by
      rw [←pow_mul, Nat.pow_mod, base, one_pow]
      decide
    omega
  intro two
  have four : 4 ∣ acnValue s (2^(t+1)*k^(j+1)) * ((s^(2^t))^(k^j)+1) :=
    mul_dvd_mul two even
  rw [axp_factor hs pr odd t j, ←pow_mul] at four
  exact acn_four s (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : t ≠ 0)) _) four

#print axioms axp_odd

/-- No division modulo p is required. If the cyclotomic value
equals q, multiply the shift q+1 by the preceding shifted power. -/
theorem axp_qualify (hs : 1 < s) (base : s%2 = 1) (pr : k.Prime)
    (odd : ¬2 ∣ k) (lo : 1 ≤ t)
    (test : ∀ p ∈ S, ¬p^7 ∣ (s^(2^t))^(k^(j+1)) + (s^(2^t))^(k^j) + 2) :
    antQualifies S ⟨s,2^(t+1)*k^(j+1)⟩ := by
  intro q _ alt p pm dv
  change acnValue s (2^(t+1)*k^(j+1)) = q ∨ acnValue s (2^(t+1)*k^(j+1)) = 2*q at alt
  have eq := alt.resolve_right fun twice => axp_odd hs base pr odd lo j
    (by rw [twice]; exact dvd_mul_right _ _)
  have prod := axp_factor hs pr odd t j
  rw [eq] at prod
  have shift : (s^(2^t))^(k^(j+1)) + (s^(2^t))^(k^j) + 2 =
      (q+1)*((s^(2^t))^(k^j)+1) := by
    rw [add_mul,prod,one_mul]
    omega
  apply test p pm
  rw [shift]
  exact dvd_mul_of_dvd_left dv _

#print axioms axp_qualify

/-- Any power of an odd prime in the odd part yields an additional
qualifying index when the modular exclusion holds for this power. -/
theorem axp_other (D : Data n S) (shape : S = crlLabels 53)
    (sm : s ∈ S) (pr : k.Prime) (dv : k^(j+1) ∣ (n.factorization s).divMaxPow 2)
    (test : ∀ p ∈ S, ¬p^7 ∣
      (s^(2^(padicValNat 2 (n.factorization s))))^(k^(j+1)) +
      (s^(2^(padicValNat 2 (n.factorization s))))^(k^j) + 2) :
    axpPair n s (k^(j+1)) ∈ antOther n S := by
  obtain ⟨hs,pos⟩ := acn_base D sm
  have odd : ¬2 ∣ k := fun two => Nat.not_dvd_divMaxPow (by decide : 1 < 2) pos.ne'
    (two.trans ((dvd_pow_self k (Nat.succ_ne_zero j)).trans dv))
  have lo : 1 ≤ padicValNat 2 (n.factorization s) :=
    (padicValNat_dvd_iff_le pos.ne').mp (by rw [pow_one]; exact cst_even D sm)
  have ne := (one_lt_pow₀ pr.one_lt (Nat.succ_ne_zero j)).ne'
  exact mem_filter.mpr ⟨axp_pair D sm dv ne, axp_qualify (by omega : 1 < s)
    (ant_bases s (shape ▸ sm)).1 pr odd lo test⟩

#print axioms axp_other

end FiveSeedForest
