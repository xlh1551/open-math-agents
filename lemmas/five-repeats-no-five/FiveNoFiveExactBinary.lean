import FiveSideComplete
namespace FiveNoFive
open Finset

private theorem prime_index_equivalence {n q p : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (odd : Odd p) (neq : (-2 : ZMod q) ≠ 1) (base : q ∣ 2^p+1) :
    q ∣ 2^(padicValNat 2 n)+1 ↔ p ∣ padicValNat 2 n := by
  have div := index_order odd base
  have ord : orderOf (-2 : ZMod q) = p := ((Nat.dvd_prime pp).mp div).resolve_left
    (fun h => neq (orderOf_eq_one_iff.mp h))
  constructor
  · intro hit
    have a := D.residue
    simpa only [ord] using index_order (Nat.odd_iff.mpr (by omega) : Odd (padicValNat 2 n)) hit
  · intro h
    exact base.trans (binary_lift D h)

theorem binary_43_iff {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    43∣2^(padicValNat 2 n)+1 ↔ 7∣padicValNat 2 n :=
  prime_index_equivalence D (by norm_num1) (by decide) (by decide +kernel) (by decide)

theorem binary_11923_iff {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    11923∣2^(padicValNat 2 n)+1 ↔ 1987∣padicValNat 2 n :=
  prime_index_equivalence D (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel)

theorem index1987_requires_53 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (hit : 1987∣padicValNat 2 n) :
    S={11,17,19,53,79} ∧ 2048∣n.factorization 11 :=
  residual11923 D big h13 (to_n (q:=11923) (by norm_num1) (by decide)
    (((binary_11923_iff D).mpr hit).trans (seed D)))

theorem exact_binary_primes {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (qp : q.Prime) (q2 : q≠2) (cut : q≤100000) :
    q∣2^(padicValNat 2 n)+1 ↔
    q=3 ∨ (q=43 ∧ 7∣padicValNat 2 n) ∨ (q=11923 ∧ 1987∣padicValNat 2 n) := by
  constructor
  · intro h
    rcases wide_binary_source D qp q2 cut h with eq|rfl|rfl
    · exact Or.inl eq
    · exact Or.inr (Or.inl ⟨rfl,(binary_43_iff D).mp h⟩)
    · exact Or.inr (Or.inr ⟨rfl,(binary_11923_iff D).mp h⟩)
  · rintro (rfl|⟨rfl,d⟩|⟨rfl,d⟩)
    · exact (show 3 ∣ 2^1+1 by decide).trans (binary_lift D (one_dvd _))
    · exact (binary_43_iff D).mpr d
    · exact (binary_11923_iff D).mpr d

/-- The exact small squarefree factor of the binary term. -/
theorem binary_small_product {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    let a := padicValNat 2 n
    ∏ q ∈ (2^a+1).primeFactors.filter (· ≤ 100000), q =
      3 * (if 7∣a then 43 else 1) * (if 1987∣a then 11923 else 1) := by
  let a := padicValNat 2 n
  change ∏ q ∈ (2^a+1).primeFactors.filter (· ≤ 100000), q = _
  have pos : 2^a+1 ≠ 0 := by positivity
  have seteq : (2^a+1).primeFactors.filter (· ≤ 100000) =
      insert 3 ((if 7∣a then {43} else ∅) ∪ (if 1987∣a then {11923} else ∅) : Finset ℕ) := by
    ext q
    constructor
    · intro m
      obtain ⟨qm,cut⟩ := mem_filter.mp m
      obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp qm
      have q2 : q≠2 := by
        rintro rfl
        have res := D.residue
        have ord : 0<a := by dsimp [a]; omega
        have even := dvd_pow_self 2 ord.ne'
        omega
      rcases (exact_binary_primes D qp q2 cut).mp dv with rfl|⟨rfl,h⟩|⟨rfl,h⟩
      · simp
      · change 7 ∣ a at h
        simp [h]
      · change 1987 ∣ a at h
        simp [h]
    · intro m
      have cases : q=3 ∨ (q=43 ∧ 7∣a) ∨ (q=11923 ∧ 1987∣a) := by
        by_cases s7 : 7∣a <;> by_cases s1987 : 1987∣a <;> simpa [s7,s1987] using m
      have qp : q.Prime := by
        rcases cases with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num1
      have q2 : q≠2 := by rcases cases with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
      have cut : q≤100000 := by rcases cases with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp, (exact_binary_primes D qp q2 cut).mpr cases, pos⟩,cut⟩
  rw [seteq]
  change ∏ q ∈ insert 3 _, q = 3 * (if 7 ∣ a then 43 else 1) * (if 1987 ∣ a then 11923 else 1)
  split_ifs <;> decide +kernel
end FiveNoFive
#print axioms FiveNoFive.binary_small_product
