import OddFiveGaussianOrders
import OddFivePrimitiveDivisors

namespace OddFiveSeeds

/-- The binary seed spends two different primes at each divisor of t except
one and three, and the quinary seed spends one prime at each divisor of e. -/
theorem full_divisor_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5)) :
    ∃ t : ℕ, padicValNat 2 n=2*t ∧ Odd t ∧
      (n.factorization 5).divisors.card+2*t.divisors.card ≤ padicValNat 2 n+1+(if 3∣t then 1 else 0) ∧
      (∀ d, d∣t → 5≤d → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣4^t+1 ∧ q∣4^t+1 ∧
        orderOf (4:ZMod p)=2*d ∧ orderOf (4:ZMod q)=2*d) := by
  obtain ⟨t,hm,ho,_,sq⟩ := joint_squarefree h hs he
  have binSq := sq.squarefree_of_dvd (dvd_mul_right _ _)
  have bin := primitive_seeds (by decide : 4≤4) ho binSq
  have quin := primitive_seeds (by decide : 4≤5) he (sq.squarefree_of_dvd (dvd_mul_left _ _))
  have twice := fun d (hd : d∣t) (big : 5≤d) => two_primitive_all_divisors ho binSq hd big
  have count := (Nat.add_le_add (divisor_count_le_seed quin)
    (weighted_seed_count ho bin (fun d => 5≤d) twice)).trans (seed_support_budget h hs he hm)
  have nz : t≠0 := by have := Nat.odd_iff.mp ho; omega
  have partition := Finset.card_filter_add_card_filter_not (s:=t.divisors) (fun d : ℕ => 5≤d)
  have small : (t.divisors.filter (fun d => ¬5≤d)) =
      (if 3∣t then ({1,3}:Finset ℕ) else {1}) := by
    ext d
    have oddD := fun (hd : d∣t) => Nat.odd_iff.mp (ho.of_dvd_nat hd)
    by_cases three : 3∣t
    · simp only [if_pos three,Finset.mem_filter,Nat.mem_divisors,nz,ne_eq,not_false_eq_true,
        and_true,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hd,sm⟩
        have := oddD hd
        omega
      · rintro (rfl|rfl) <;> simp [three]
    · simp only [if_neg three,Finset.mem_filter,Nat.mem_divisors,nz,ne_eq,not_false_eq_true,and_true,Finset.mem_singleton]
      constructor
      · rintro ⟨hd,sm⟩
        have := oddD hd
        have ne3 : d≠3 := fun eq => three (eq ▸ hd)
        omega
      · rintro rfl
        simp
  rw [small] at partition
  refine ⟨t,hm,ho,?_,twice⟩
  by_cases three : 3∣t
  · simp only [if_pos three,Finset.card_pair (by decide : (1:ℕ)≠3)] at partition ⊢
    omega
  · simp only [if_neg three,Finset.card_singleton] at partition ⊢
    omega

#print axioms full_divisor_budget
end OddFiveSeeds
