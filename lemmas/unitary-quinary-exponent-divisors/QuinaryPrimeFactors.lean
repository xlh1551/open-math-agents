import QuinaryOddMultiple
namespace UnitaryQuinarySieve

private theorem split_dvd {e A p : ℕ} (pp : p.Prime) (pd : p∣e) (pa : ¬p∣A)
    (eqn : e=A*(e/A)) : p∣e/A :=
  (pp.dvd_mul.mp (eqn ▸ pd : p∣A*(e/A))).resolve_left pa

/-- If the exponent of five is two modulo four, its odd part is 550-rough. -/
theorem two_mod_four_rough {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ev : n.factorization 5%4=2)
    (pp : p.Prime) (p2 : p≠2) (pd : p∣n.factorization 5) : 557≤p := by
  let e := n.factorization 5
  have rem : e%4=2 := ev
  have eqn : e=2*(e/2) := by omega
  have odd : Odd (e/2) := Nat.odd_iff.mpr (by omega)
  by_contra! small
  have eval : ∀ i : Fin 557, (550 < i.val) → ¬i.val.Prime := by decide +kernel
  have hi : p≤550 := by
    by_contra! gt
    exact eval ⟨p,small⟩ gt pp
  have pd' := split_dvd pp pd (fun dv => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv)) eqn
  have vals := scaled_prime h hs eqn odd pp pd' (by decide) (by change 2*p≤1100;omega)
  have exclude : ∀ i : Fin 551, (2 ≤ i.val) → i.val%2=1 →
      ¬(2*i.val=2 ∨ 2*i.val=4 ∨ 2*i.val∈residualExponents) := by decide +kernel
  exact exclude ⟨p,by omega⟩ pp.two_le (Nat.odd_iff.mp (pp.odd_of_ne_two p2)) vals

/-- In the four modulo eight branch, only four odd primes below 277 may divide the exponent. -/
theorem four_mod_eight_factors {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ev : n.factorization 5%8=4)
    (pp : p.Prime) (p2 : p≠2) (pd : p∣n.factorization 5) :
    p∈[139,191,199,257] ∨ 277≤p := by
  let e := n.factorization 5
  have rem : e%8=4 := ev
  have eqn : e=4*(e/4) := by omega
  have odd : Odd (e/4) := Nat.odd_iff.mpr (by omega)
  by_cases big : 277≤p
  · exact Or.inr big
  have eval : ∀ i : Fin 277, (275 < i.val) → ¬i.val.Prime := by decide +kernel
  have hi : p≤275 := by
    by_contra! gt
    exact eval ⟨p,by omega⟩ gt pp
  have no4 : ¬p∣4 := by
    change ¬p∣2^2
    exact fun dv => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have vals := scaled_prime h hs eqn odd pp (split_dvd pp pd no4 eqn) (by decide) (by change 4*p≤1100;omega)
  have restrict : ∀ i : Fin 276, (2 ≤ i.val) → i.val≠2 →
      (4*i.val=2 ∨ 4*i.val=4 ∨ 4*i.val∈residualExponents) → i.val∈[139,191,199,257] := by decide +kernel
  exact Or.inl (restrict ⟨p,by omega⟩ pp.two_le p2 vals)

/-- Every prime factor of an odd quinary exponent below 1103 is one of six primes. -/
theorem odd_prime_divisors {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (odd : Odd (n.factorization 5)) (pp : p.Prime) (pd : p∣n.factorization 5) :
    p∈[853,907,937,991,1021,1051] ∨ 1103≤p := by
  by_cases big : 1103≤p
  · exact Or.inr big
  have eval : ∀ i : Fin 1103, (1100 < i.val) → ¬i.val.Prime := by decide +kernel
  have hi : p≤1100 := by
    by_contra! gt
    exact eval ⟨p,by omega⟩ gt pp
  have vals := scaled_prime h hs (A:=1) (one_mul _).symm odd pp pd (by decide) (by simpa using hi)
  simp only [one_mul] at vals
  have po := odd.of_dvd_nat pd
  have restrict : ∀ i : Fin 1101, (2 ≤ i.val) → i.val%2=1 →
      (i.val=2 ∨ i.val=4 ∨ i.val∈residualExponents) → i.val∈[853,907,937,991,1021,1051] := by decide +kernel
  exact Or.inl (restrict ⟨p,by omega⟩ pp.two_le (Nat.odd_iff.mp po) vals)

#print axioms two_mod_four_rough
#print axioms four_mod_eight_factors
#print axioms odd_prime_divisors
end UnitaryQuinarySieve
