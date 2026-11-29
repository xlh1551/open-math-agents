import FermatSquarefreeSources
namespace FermatSquarefree
open EvenFiveSource

private theorem product_specs {D : ℕ} {S : Finset ℕ} (sub : S⊆D.primeFactors) :
    (∏ p∈S,p)∣D ∧ Squarefree (∏ p∈S,p) ∧ (∏ p∈S,p).primeFactors=S := by
  have prime : ∀ p∈S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (sub hp)
  refine ⟨(Finset.prod_dvd_prod_of_subset S D.primeFactors id sub).trans D.prod_primeFactors_dvd,?_,Nat.primeFactors_prod prime⟩
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((prime p hp).coprime_iff_not_dvd.mpr
      (fun dv => ne ((Nat.prime_dvd_prime_iff_eq (prime p hp) (prime q hq)).mp dv)))
  · exact fun p hp => (prime p hp).squarefree

theorem exponential_budget {n D : ℕ} (C : Core n D) (big : 1<D) :
    2^D.primeFactors.card ≤ n.factorization 5 := by
  classical
  let A := D.primeFactors.powerset.erase ∅
  let B := (simple n).filter (fun q => Odd ((q+1).factorization 5))
  have pick {S : Finset ℕ} (mem : S∈A) :
      ∃ q∈B, orderOf (2:ZMod q)=2*(∏ p∈S,p) := by
    obtain ⟨ne,ss⟩ := Finset.mem_erase.mp mem
    have ⟨dv,sq,eq⟩ := product_specs (Finset.mem_powerset.mp ss)
    have large : 1<(∏ p∈S,p) := by
      have nn := sq.ne_zero
      by_contra! no
      have one : (∏ p∈S,p)=1 := by omega
      rw [one] at eq
      exact ne (by simpa using eq.symm)
    obtain ⟨q,qm,_,_,_,odd,ord⟩ := squarefree_five_source C dv large sq
    exact ⟨q,Finset.mem_filter.mpr ⟨qm,odd⟩,ord⟩
  let f (S : Finset ℕ) := if hS : S∈A then (pick hS).choose else 0
  have spec {S : Finset ℕ} (mem : S∈A) : f S∈B ∧ orderOf (2:ZMod (f S))=2*(∏ p∈S,p) := by
    rw [show f S=(pick mem).choose from dif_pos mem]
    exact (pick mem).choose_spec
  have card : A.card≤B.card := by
    apply Finset.card_le_card_of_injOn f (fun _ h => (spec h).1)
    intro S hs T ht eq
    have a := (spec hs).2
    have b := (spec ht).2
    rw [eq] at a
    have same : (∏ p∈S,p)=(∏ p∈T,p) := by omega
    have os := (product_specs (Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2)).2.2
    have ot := (product_specs (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2)).2.2
    exact os.symm.trans ((congrArg Nat.primeFactors same).trans ot)
  have weight : B.card≤n.factorization 5 := by
    rw [C.accounting]
    calc B.card = ∑ q∈B,(1:ℕ) := by simp
         _ ≤ ∑ q∈B,(q+1).factorization 5 := Finset.sum_le_sum (fun q hq => by
           have k := Nat.odd_iff.mp (Finset.mem_filter.mp (show q∈B from hq)).2
           omega)
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have sz := Finset.card_erase_add_one (show (∅ : Finset ℕ)∈D.primeFactors.powerset by simp)
  change A.card+1=D.primeFactors.powerset.card at sz
  rw [Finset.card_powerset] at sz
  have pc := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr big)
  have two : 2∣2^D.primeFactors.card := dvd_pow_self 2 pc.ne'
  have ev := even_iff_two_dvd.mp C.even
  omega

theorem prime_core_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (fp : (2^(2^((padicValNat 2 n).factorization 2))+1).Prime) :
    2^(index n).primeFactors.card ≤ n.factorization 5 := by
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have high := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) mp.ne').mp four
  have bound := Nat.pow_le_pow_right (by decide : 0<2) high
  exact exponential_budget (prime_core h hs four fp) (by dsimp [index]; omega)

#print axioms exponential_budget
#print axioms prime_core_budget
end FermatSquarefree
