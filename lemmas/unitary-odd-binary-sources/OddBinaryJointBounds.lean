import OddBinaryFiveSources
namespace OddBinarySources
open FourEightSupplier FermatSquarefree EvenFiveSource

theorem squarefree_binary_source {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (dd : d∣padicValNat 2 n) (high : 1<d) (sf : Squarefree d) :
    ∃ q∈simple n, q.Prime ∧ q∣2^d+1 ∧ q%120=19 ∧ Odd ((q+1).factorization 5) ∧
      orderOf (2:ZMod q)=2*d := by
  obtain ⟨q,qm,qp,qb,qr,odd,ord⟩ := squarefree_five_source (odd_core h hs mo) dd high sf
  exact ⟨q,qm,qp,qb.trans (block_dvd (by omega)),qr,odd,ord⟩

theorem all_divisor_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) :
    (padicValNat 2 n).divisors.card≤(binaryRoots n).card := by
  let m := padicValNat 2 n
  have no2 : 2∉(2^m+1).primeFactors := by
    intro mem
    have := (Nat.mem_primeFactors.mp mem).2.1
    have := dvd_pow_self 2 (show m≠0 by have := Nat.odd_iff.mp mo; dsimp [m]; omega)
    omega
  have no5 : 5∉(2^m+1).primeFactors := fun mem => five_absent mo (Nat.dvd_of_mem_primeFactors mem)
  have bound := OddFiveSeeds.divisor_count_le_seed (EvenFiveOrders.binary_primitive mo (odd_core h hs mo).square)
  change m.divisors.card≤((2^m+1).primeFactors.erase 2).card at bound
  change m.divisors.card≤((2^m+1).primeFactors.erase 5).card
  simpa only [Finset.erase_eq_of_notMem no2,Finset.erase_eq_of_notMem no5] using bound

theorem divisor_product_specs {m : ℕ} {S : Finset ℕ} (sub : S⊆m.primeFactors) :
    (∏ p∈S,p)∣m ∧ Squarefree (∏ p∈S,p) ∧ (∏ p∈S,p).primeFactors=S := by
  have prime : ∀ p∈S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (sub hp)
  refine ⟨(Finset.prod_dvd_prod_of_subset S m.primeFactors id sub).trans m.prod_primeFactors_dvd,?_,Nat.primeFactors_prod prime⟩
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((prime p hp).coprime_iff_not_dvd.mpr
      (fun dv => ne ((Nat.prime_dvd_prime_iff_eq (prime p hp) (prime q hq)).mp dv)))
  · exact fun p hp => (prime p hp).squarefree

theorem squarefree_binary_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) :
    2^(padicValNat 2 n).primeFactors.card≤((binaryRoots n).filter (fun p => p%8=3)).card := by
  classical
  let m := padicValNat 2 n
  let A := m.primeFactors.powerset
  let B := (binaryRoots n).filter (fun p => p%8=3)
  have pick {S : Finset ℕ} (mem : S∈A) :
      ∃ q∈B, orderOf (2:ZMod q)=2*(∏ p∈S,p) := by
    obtain ⟨dv,sq,_⟩ := divisor_product_specs (Finset.mem_powerset.mp mem)
    by_cases high : 1<(∏p∈S,p)
    · obtain ⟨q,_,qp,qd,qr,_,ord⟩ := squarefree_binary_source h hs mo dv high sq
      have qm : q∈binaryRoots n := Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr
        ⟨qp,qd.trans (OddFiveSeeds.odd_divisor_seed (b:=2) mo dv),by positivity⟩⟩
      exact ⟨q,Finset.mem_filter.mpr ⟨qm,by omega⟩,ord⟩
    · have eq : (∏p∈S,p)=1 := by have nz := sq.ne_zero; omega
      have d3 : 3∣2^m+1 := by simpa only [one_pow] using mo.nat_add_dvd_pow_add_pow 2 1
      have qm : 3∈binaryRoots n := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
        ⟨Nat.prime_three,d3,by positivity⟩⟩
      refine ⟨3,Finset.mem_filter.mpr ⟨qm,by decide⟩,?_⟩
      rw [eq,mul_one]
      exact orderOf_eq_prime (by decide) (by decide)
  let f (S : Finset ℕ) := if hm : S∈A then (pick hm).choose else 0
  have spec {S : Finset ℕ} (mem : S∈A) : f S∈B ∧ orderOf (2:ZMod (f S))=2*(∏p∈S,p) := by
    rw [show f S=(pick mem).choose from dif_pos mem]
    exact (pick mem).choose_spec
  have card : A.card≤B.card := by
    apply Finset.card_le_card_of_injOn f (fun _ hm => (spec hm).1)
    intro S hs T ht same
    have a := (spec hs).2
    have b := (spec ht).2
    rw [same] at a
    have eql : (∏p∈S,p)=(∏p∈T,p) := by omega
    exact (divisor_product_specs (Finset.mem_powerset.mp hs)).2.2.symm.trans
      ((congrArg Nat.primeFactors eql).trans (divisor_product_specs (Finset.mem_powerset.mp ht)).2.2)
  simpa only [A,Finset.card_powerset] using card

theorem joint_odd_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (four : n.factorization 5%8=4) :
    recurringCount n + (padicValNat 2 n).divisors.card + 2^(padicValNat 2 n).primeFactors.card + 5
      ≤ padicValNat 2 n := by
  have a := full_count h hs four
  have b := all_divisor_count h hs mo
  have c := squarefree_binary_count h hs mo
  have cap := weighted_joint_support h hs four
  omega
end OddBinarySources
