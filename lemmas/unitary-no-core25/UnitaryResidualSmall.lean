import UnitaryCheckedBase
namespace UnitaryResidual
open UnitaryCheckedBase
structure Balance (m : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  five : 5 ∉ P
  eqn : (2^m+1)*26*(∏ p ∈ P, (p+1)) = 2^(m+1)*25*(∏ p ∈ P, p)
theorem core_factors : ∀ c : ℕ, c.Prime → c ∣ 25 → c ∈ ({5} : Finset ℕ) := by
  intro c hc hd
  exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp
      (hc.dvd_of_dvd_pow (show c ∣ 5^2 from hd)))
theorem root {m q : ℕ} {P : Finset ℕ} (C : Balance m P) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
    (hd : q ∣ (2^m+1)*26) : q ∈ P :=
  S_mem C.primes core_factors C.eqn hq h2 (by simpa using h5) (hd.mul_right _)
theorem child {m p q : ℕ} {P : Finset ℕ} (C : Balance m P) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
    (hp : p ∈ P) (hd : q ∣ p+1) : q ∈ P :=
  S_mem C.primes core_factors C.eqn hq h2 (by simpa using h5)
    ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hp)).mul_left _)
theorem no_factor {m q : ℕ} {P : Finset ℕ} (C : Balance m P) (hq : q.Prime) (hn : q ∉ P) :
    ¬ q ∣ ∏ p ∈ P, p := by
  intro hd
  obtain ⟨p,hp,hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact hn (((Nat.prime_dvd_prime_iff_eq hq (C.primes p hp).1).mp hqp) ▸ hp)
def forbidden (m q : ℕ) := if q=2 then 2^(m+2) else if q=5 then 125 else q*q
theorem kill {m q : ℕ} {P : Finset ℕ} (C : Balance m P) (hq : q.Prime) (S : Finset ℕ) (hs : S ⊆ P)
    (hd : forbidden m q ∣ (2^m+1)*26*(∏ p ∈ S, (p+1))) : False := by
  have hh := hd.trans (Nat.mul_dvd_mul_left ((2^m+1)*26) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) hs))
  by_cases h2 : q=2
  · subst q
    change 2^(m+1+1) ∣ _ at hh
    rw [C.eqn,pow_succ (2:ℕ) (m+1),mul_assoc] at hh
    have h := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(m+1)) hh
    rcases Nat.prime_two.dvd_mul.mp h with h|h
    · exact (by decide : ¬ 2 ∣ 25) h
    · exact no_factor C Nat.prime_two (fun h => (C.primes 2 h).2 rfl) h
  by_cases h5 : q=5
  · subst q
    change 125 ∣ _ at hh
    rw [C.eqn] at hh
    have h125 : 25 * 5 ∣ 25 * (2^(m+1) * ∏ p ∈ P, p) := by
      simpa only [show (125:ℕ)=25*5 by decide, mul_left_comm, mul_assoc, mul_comm] using hh
    have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<25) h125
    rcases Nat.prime_five.dvd_mul.mp h with h|h
    · exact (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
    · exact no_factor C Nat.prime_five C.five h
  rw [forbidden,if_neg h2,if_neg h5] at hh
  exact S_sq C.primes core_factors C.eqn hq h2 (by simpa using h5) hh
#print axioms kill
end UnitaryResidual
