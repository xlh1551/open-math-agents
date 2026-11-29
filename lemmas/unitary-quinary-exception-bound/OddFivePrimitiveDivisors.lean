import OddFivePolynomialTransfer
import OddFiveOrderCongruences
import OddFiveWeightedBudget
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

namespace OddFiveSeeds
open Polynomial

private theorem cyclotomic_dvd_plus {b d : ℕ} (hb : 4 ≤ b) (hd : 0 < d) :
    ((cyclotomic (2*d) ℤ).eval (b:ℤ)).natAbs ∣ b^d+1 := by
  have proper : d ∈ (2*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have hp := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  exact eval_divides_plus hb hd _ hp

/-- A squarefree odd-exponent seed with base at least four supplies an odd
prime of exact order 2d for every d dividing the exponent. -/
theorem primitive_seeds {b u : ℕ} (hb : 4≤b) (odd : Odd u) (sq : Squarefree (b^u+1)) :
    PrimitiveSeeds b u := by
  intro d hd
  have uz : u≠0 := by have := Nat.odd_iff.mp odd; omega
  have dpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero uz)
  let F := (cyclotomic (2*d) ℤ).eval (b:ℤ)
  have large := sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=b) (by omega) (by omega)
  have fs : F.natAbs ∣ b^u+1 := (cyclotomic_dvd_plus hb dpos).trans (odd_divisor_seed odd hd)
  obtain ⟨p,pp,p2,pf⟩ := odd_prime_factor (x:=F.natAbs) (by dsimp [F]; omega) (sq.squarefree_of_dvd fs)
  have ps := pf.trans fs
  have pn : ¬p∣2*d := by
    intro h
    rcases pp.dvd_mul.mp h with h|h
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
    · have c := exponent_coprime odd sq
      exact pp.not_dvd_one (c ▸ Nat.dvd_gcd (h.trans hd) ps)
  letI : Fact p.Prime := ⟨pp⟩
  letI : NeZero (((2*d:ℕ):ZMod p)) := ⟨fun eq => pn ((ZMod.natCast_eq_zero_iff _ _).mp eq)⟩
  have root : (cyclotomic (2*d) (ZMod p)).IsRoot (b:ZMod p) := by
    simpa only [map_cyclotomic_int] using root_of_eval_prime (cyclotomic (2*d) ℤ) pf
  exact ⟨p,pp,p2,ps,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

/-- Simultaneous order witnesses in both seed factors, with a global count. -/
theorem simultaneous_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧ Odd t ∧ ¬5∣t ∧
      PrimitiveSeeds 5 (n.factorization 5) ∧ PrimitiveSeeds 4 t ∧
      (n.factorization 5).divisors.card+t.divisors.card ≤ padicValNat 2 n := by
  obtain ⟨t,hm,ho,h5,sq⟩ := joint_squarefree h hs he
  have b := primitive_seeds (by decide : 4≤4) ho (sq.squarefree_of_dvd (dvd_mul_right _ _))
  have a := primitive_seeds (by decide : 4≤5) he (sq.squarefree_of_dvd (dvd_mul_left _ _))
  exact ⟨t,hm,ho,h5,a,b,divisor_budget h hs he hm b a⟩

/-- Both primitive families and the extra binary prime at prime-power indices
are counted within the full odd-prime support of the unitary perfect number. -/
theorem weighted_orders {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧
      (n.factorization 5).divisors.card+t.divisors.card+primePowerBonus t ≤ padicValNat 2 n ∧
      (∀ d, d∣n.factorization 5 → 1<d → ∃ p : ℕ, p.Prime ∧ p∣5^(n.factorization 5)+1 ∧
        n.factorization p=1 ∧ orderOf (5:ZMod p)=2*d ∧ 6*d ∣ p-1 ∧ 6*d+1≤p) ∧
      (∀ d, d∣t → 1<d → ∃ p : ℕ, p.Prime ∧ p∣4^t+1 ∧ n.factorization p=1 ∧
        orderOf (2:ZMod p)=4*d ∧ Nat.lcm 3 (4*d) ∣ p-1) := by
  obtain ⟨t,hm,ho,_,sq⟩ := joint_squarefree h hs he
  have binSq := sq.squarefree_of_dvd (dvd_mul_right _ _)
  have bin := primitive_seeds (by decide : 4≤4) ho binSq
  have quin := primitive_seeds (by decide : 4≤5) he (sq.squarefree_of_dvd (dvd_mul_left _ _))
  have cost := (Nat.add_le_add (divisor_count_le_seed quin) (binary_weighted_count ho binSq bin)).trans
    (seed_support_budget h hs he hm)
  exact ⟨t,hm,by simpa only [Nat.add_assoc] using cost,
    fun _ hd big => five_progression h hs he quin hd big,
    fun _ hd big => four_progression h hs he hm bin hd big⟩

#print axioms weighted_orders
#print axioms primitive_seeds
#print axioms simultaneous_orders
end OddFiveSeeds
