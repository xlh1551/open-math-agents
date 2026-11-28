import UnitaryLargeGeneral
import UnitaryEvenTwoGeneral
import UnitaryResidualNoSmall
namespace UnitaryGeneral
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup H2_two_adic_classes H2_two_adic_r14)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2 (lift_exp core25_data)

theorem large_impossible {m : ℕ} {P : Finset ℕ} (C : UnitaryResidual.Balance m P) (hm : 64≤m)
    (h3 : 3 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (large : ∀ p ∈ P, 3 ∣ p+1 → 1000000 ≤ p) : False := by
  obtain ⟨h19,h79⟩ := pair_large UnitaryFiveLeaf.ledger C.primes C.five C.eqn large (by omega)
  apply UnitaryJoint.Full.impossible (UnitaryJoint.context_of_balance C.primes C.eqn C.five hm large) C.five
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem odd_impossible {m : ℕ} {P : Finset ℕ} (C : UnitaryResidual.Balance m P) (odd : m%2=1)
    (hm : 64≤m) : False := by
  obtain ⟨s1,s2,_,s4,_,_,s7,_⟩ := facts C.primes UnitaryResidual.core_factors C.eqn
  have root := three_dvd_two_pow_add_one odd
  have h3 := s2 3 Nat.prime_three (by decide) (by decide) root
  have h13 := s7 13 (by decide) (by decide) (by decide) (by decide)
  have h7 := s1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  exact large_impossible C hm h3 h7 h13 (fun p hp hd =>
    (s4 3 Nat.prime_three (by decide) (by decide) root p hp hd).elim)

theorem pow19_of_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (h4 : padicValNat 2 n % 4 = 0) : 2^19 ∣ padicValNat 2 n := by
  obtain ⟨_,_,_,_,_,_,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,_,_⟩ :=
    H2_two_adic_classes h Nat.prime_five (by decide) (by decide) hs
  have c24 := H2_two_adic_r14 h Nat.prime_five (by decide) (by decide) hs
  have v2 : padicValNat 2 n % 2^2=0 := h4
  have v3 := lift_exp (r:=2) v2 (c6 (by decide))
  have v4 := lift_exp (r:=3) v3 (c7 (by decide) (by decide) (by decide))
  have v5 := lift_exp (r:=4) v4 (c8)
  have v6 := lift_exp (r:=5) v5 (c9)
  have v7 := lift_exp (r:=6) v6 (c10)
  have v8 := lift_exp (r:=7) v7 (c11)
  have v9 := lift_exp (r:=8) v8 (c12)
  have v10 := lift_exp (r:=9) v9 (c13)
  have v11 := lift_exp (r:=10) v10 (c14)
  have v12 := lift_exp (r:=11) v11 (c15 (by decide))
  have v13 := lift_exp (r:=12) v12 (c16)
  have v14 := lift_exp (r:=13) v13 (c17)
  have v15 := lift_exp (r:=14) v14 (c24)
  have v16 := lift_exp (r:=15) v15 (c18)
  have v17 := lift_exp (r:=16) v16 (c19)
  have v18 := lift_exp (r:=17) v17 (c20)
  have v19 := lift_exp (r:=18) v18 (c21)
  exact Nat.dvd_of_mod_eq_zero v19

/-- There is no unitary perfect number whose only repeated odd prime is 5 and for which 5
has exponent exactly two. The exponent of 2 is unrestricted. -/
theorem core25_impossible (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=2) : False := by
  obtain ⟨hP,h5,E⟩ := setup hn hs
  rw [he] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ))
  let m := padicValNat 2 n
  have C : UnitaryResidual.Balance m P := ⟨hP,h5,E⟩
  by_cases small : m≤63
  · exact UnitaryResidual.no_small C small
  by_cases odd : m%2=1
  · exact odd_impossible C odd (by omega)
  by_cases two : m%4=2
  · exact small (OMA.P_Erdos1052_z5_e2.even_two_bound hn hs he two)
  have hd := pow19_of_four hn hs (show m%4=0 by omega)
  obtain ⟨h3,large,h13,h7⟩ := core25_data C.primes C.eqn hd (by omega : 13≤m)
  exact large_impossible C (by omega) h3 h7 h13 large
#print axioms large_impossible
#print axioms odd_impossible
#print axioms pow19_of_four
#print axioms core25_impossible
end UnitaryGeneral
