import OddBinaryDoubleOrders
namespace OddBinarySources
open FourEightSupplier

def threeModFourCount (m : ℕ) : ℕ := (m.primeFactors.filter (fun p => p%4=3)).card

theorem exact_double_count {m : ℕ} (mo : Odd m) :
    binaryDoubleCount m+1+(threeModFourCount m).choose 2=2^m.primeFactors.card := by
  classical
  let P := m.primeFactors
  let T := P.filter (fun p => p%4=3)
  let Q := insert (∅ : Finset ℕ) (T.powersetCard 2)
  let A := P.powerset \ Q
  let B := m.divisors.filter doubleIndex
  have mp : m≠0 := by have := Nat.odd_iff.mp mo;omega
  have sub : Q⊆P.powerset := by
    intro S h
    rcases Finset.mem_insert.mp h with eq|hm
    · simp [eq]
    · exact Finset.mem_powerset.mpr ((Finset.mem_powersetCard.mp hm).1.trans (Finset.filter_subset ..))
  have admissible {S : Finset ℕ} (hm : S∈A) : (∏p∈S,p)∈B := by
    obtain ⟨inside,rest⟩ := Finset.mem_sdiff.mp hm
    have ss := Finset.mem_powerset.mp inside
    obtain ⟨dv,sq,pr⟩ := divisor_product_specs ss
    have ne : S≠∅ := fun eq => rest (eq ▸ Finset.mem_insert_self ..)
    have hi : 1<(∏p∈S,p) := by
      by_contra! small
      have one : (∏p∈S,p)=1 := by have nz := sq.ne_zero;omega
      rw [one,Nat.primeFactors_one] at pr
      exact ne pr.symm
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,mp⟩,hi,sq,?_⟩
    rw [pr]
    by_contra! bad
    apply rest (Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr ⟨?_,bad.1⟩))
    intro p pm
    have hp := Nat.dvd_of_mem_primeFactors (ss pm)
    have po := Nat.odd_iff.mp (mo.of_dvd_nat hp)
    exact Finset.mem_filter.mpr ⟨ss pm,by have := bad.2 p pm;omega⟩
  have opposite {d : ℕ} (hm : d∈B) : d.primeFactors∈A := by
    obtain ⟨mem,hi,sq,extra⟩ := Finset.mem_filter.mp hm
    have inc := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors mem) mp
    apply Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr inc,?_⟩
    intro omittedSet
    rcases Finset.mem_insert.mp omittedSet with empty|pair
    · exact (Nat.nonempty_primeFactors.mpr hi).ne_empty empty
    · obtain ⟨ss,card⟩ := Finset.mem_powersetCard.mp pair
      rcases extra with ne|⟨p,pm,one⟩
      · exact ne card
      · have three := (Finset.mem_filter.mp (ss pm)).2
        omega
  have card : A.card=B.card := Finset.card_bij' (fun S _ => ∏p∈S,p) (fun d _ => d.primeFactors)
    (fun _ => admissible) (fun _ => opposite)
    (fun S hm => (divisor_product_specs (Finset.mem_powerset.mp (Finset.mem_sdiff.mp hm).1)).2.2)
    (fun d hm => Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hm).2.2.1)
  have non : (∅ : Finset ℕ)∉T.powersetCard 2 := by simp
  have cap := Finset.card_sdiff_add_card_eq_card sub
  change A.card+Q.card=P.powerset.card at cap
  rw [card,Finset.card_powerset] at cap
  have size : Q.card=(threeModFourCount m).choose 2+1 := by
    change (insert (∅ : Finset ℕ) (T.powersetCard 2)).card=_
    rw [Finset.card_insert_of_notMem non,Finset.card_powersetCard];rfl
  rw [size] at cap
  change B.card+1+(threeModFourCount m).choose 2=2^P.card
  omega

theorem explicit_joint_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (four : n.factorization 5%8=4) :
    recurringCount n + (padicValNat 2 n).divisors.card + 2*2^(padicValNat 2 n).primeFactors.card + 4 ≤
      padicValNat 2 n + (threeModFourCount (padicValNat 2 n)).choose 2 := by
  have a := exact_double_count mo
  have b := joint_double_exponents h hs mo four
  omega
end OddBinarySources
