import OddFiveSeedArithmetic

namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

/-- Each divisor of the exponent is realized as half an exact multiplicative order. -/
def PrimitiveSeeds (b u : ℕ) : Prop :=
  ∀ d : ℕ, d∣u → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^u+1 ∧ orderOf (b:ZMod p)=2*d

theorem divisor_count_le_seed {u b : ℕ} (cover : PrimitiveSeeds b u) :
    u.divisors.card ≤ ((b^u+1).primeFactors.erase 2).card := by
  classical
  let f (d : ℕ) := if hd : d ∣ u then (cover d hd).choose else 0
  have spec {d : ℕ} (hd : d∣u) :
      (f d).Prime ∧ f d ≠ 2 ∧ f d ∣ b^u+1 ∧ orderOf (b:ZMod (f d))=2*d := by
    have eqf : f d = (cover d hd).choose := dif_pos hd
    rw [eqf]
    exact (cover d hd).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro d hd
    obtain ⟨pp,p2,pd,_⟩ := spec (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,pd,by omega⟩⟩
  · intro d hd d' hd' eq
    have a := (spec (Nat.dvd_of_mem_divisors hd)).2.2.2
    have a' := (spec (Nat.dvd_of_mem_divisors hd')).2.2.2
    rw [eq] at a
    omega

/-- The odd factors of a unitary-perfect number spend one factor of two
apiece. An odd exponent at 3 spends a second factor of two. -/
theorem odd_prime_count_le_two_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : Odd (n.factorization 3)) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n := by
  let O := n.primeFactors.erase 2
  let C := fun p : ℕ => 1+p^(n.factorization p)
  have nz := h.2.ne'
  have m3 : 3 ∈ O := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by have := Nat.odd_iff.mp h3; omega), nz⟩⟩
  have extra : 4∣C 3 := by
    simpa [C,Nat.add_comm] using h3.nat_add_dvd_pow_add_pow 3 1
  have rest : 2^(O.erase 3).card ∣ ∏ p ∈ O.erase 3,C p := by
    have dv : ∀ p ∈ O.erase 3, 2 ∣ C p := by
      intro p hp
      have mem := Finset.mem_erase.mp (show p∈O from Finset.mem_of_mem_erase hp)
      have odd := (Nat.prime_of_mem_primeFactors mem.2).odd_of_ne_two mem.1
      have op := Nat.odd_iff.mp (show Odd (p^(n.factorization p)) from odd.pow)
      dsimp [C]
      omega
    simpa using Finset.prod_dvd_prod_of_dvd (s:=O.erase 3) (fun _ => (2:ℕ)) C dv
  have split := Nat.mul_dvd_mul extra rest
  rw [Finset.mul_prod_erase O C m3] at split
  have cardEq := Finset.card_erase_add_one m3
  have expEq : 4*2^(O.erase 3).card = 2^(O.card+1) := by
    rw [← cardEq,pow_succ,pow_succ]
    ring
  rw [expEq] at split
  have all := Finset.prod_dvd_prod_of_subset O n.primeFactors C (Finset.erase_subset ..)
  change (∏ p ∈ O,C p) ∣ ∏ p ∈ n.primeFactors,(1+p^n.factorization p) at all
  rw [prod_eq_two_mul h] at all
  have bound := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2≠0) nz)).mp (split.trans all)
  rw [Nat.factorization_mul (by decide : 2≠0) nz, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two] at bound
  change O.card ≤ _
  omega

private theorem seed_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) : q^(n.factorization q)+1 ∣ 2*n := by
  rw [Nat.add_comm,←prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^(n.factorization r)) hq

theorem seed_support_budget {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (hm : padicValNat 2 n=2*t) :
    ((5^(n.factorization 5)+1).primeFactors.erase 2).card+((4^t+1).primeFactors.erase 2).card
      ≤ padicValNat 2 n := by
  let e := n.factorization 5
  let A := 5^e+1
  let B := 4^t+1
  let S (x : ℕ) := x.primeFactors.erase 2
  obtain ⟨t',hm',_,_,_,_,cop⟩ := seed_coprimality h hs he
  have tt : t'=t := by omega
  subst t'
  have htwo := two_dvd_of_isUnitaryPerfect h
  have five := ((hs 5).mpr rfl).2.2
  have fiveN : 5∣n := (show 5∣5^2 by decide).trans five
  have m5 := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fiveN,h.2.ne'⟩
  have a : A ∣ 2*n := seed_dvd h m5
  have b := seed_dvd h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,htwo,h.2.ne'⟩)
  rw [Nat.factorization_def n Nat.prime_two,hm,pow_mul] at b
  have take {x p : ℕ} (hx : x∣2*n) (hp : p∈S x) : p∈S n := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp mem
    rcases pp.dvd_mul.mp (pd.trans hx) with y|y
    · exact (ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp y)).elim
    · exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pp,y,h.2.ne'⟩⟩
  have disj : Disjoint (S A) (S B) := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    have ma := Nat.mem_primeFactors.mp (Finset.mem_erase.mp ha).2
    have mb := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hb).2
    exact ma.1.not_dvd_one (cop ▸ (Nat.dvd_gcd mb.2.1 ma.2.1))
  have sub : S A ∪ S B ⊆ S n := Finset.union_subset (fun _ hx => take a hx) (fun _ hx => take b hx)
  have d3 : 3∣A := (show 3∣5+1 by decide).trans (by simpa [A,e] using he.nat_add_dvd_pow_add_pow 5 1)
  have s3 := take a (Finset.mem_erase.mpr ⟨(by decide : 3≠2),Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,(show A≠0 from Nat.succ_ne_zero _)⟩⟩)
  have hd3 := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp s3).2
  have pos := Nat.prime_three.factorization_pos_of_dvd h.2.ne' hd3
  have single : n.factorization 3=1 := by
    by_contra! ne
    have p9 := (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr (show 2≤n.factorization 3 by omega)
    exact (by decide : (3:ℕ)≠5) ((hs 3).mp ⟨Nat.prime_three,by decide,p9⟩)
  calc (S A).card+(S B).card = (S A ∪ S B).card := (Finset.card_union_of_disjoint disj).symm
       _ ≤ (S n).card := Finset.card_le_card sub
       _ ≤ _ := odd_prime_count_le_two_exponent h (by simp [single])

theorem divisor_budget {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (hm : padicValNat 2 n=2*t) (bin : PrimitiveSeeds 4 t) (quin : PrimitiveSeeds 5 (n.factorization 5)) :
    (n.factorization 5).divisors.card+t.divisors.card ≤ padicValNat 2 n := by
  exact (Nat.add_le_add (divisor_count_le_seed quin) (divisor_count_le_seed bin)).trans
    (seed_support_budget h hs he hm)

#print axioms seed_support_budget
#print axioms odd_prime_count_le_two_exponent
#print axioms divisor_budget
end OddFiveSeeds
