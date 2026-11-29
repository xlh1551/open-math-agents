import FivePrimeCatalogComplete
namespace FivePrimeComplements
open FiveNoFive FiveBothOrders FivePrimeComplementRule FermatSquarefree Finset
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

theorem family_of_composite {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (hi : 7<p)
    (comp : ¬(block p).Prime) : 2≤(orderFamily n S p).card := by
  classical
  by_cases sm : ∃q∈(block p).primeFactors,q≤billionThreshold
  · obtain ⟨q,qm,cap⟩ := sm
    have qp := Nat.prime_of_mem_primeFactors qm
    have dv := (Nat.dvd_of_mem_primeFactors qm).trans (block_dvd pp.pos)
    obtain ⟨d,row,_⟩ := (FiveHundredRows.exact_all D big h13 pa qp cap).mp dv
    have chk : FiveHundredRows.rows.all (fun t => survivors.contains t)=true := by decide +kernel
    have sup := List.contains_iff_mem.mp (List.all_eq_true.mp chk (d,q) row)
    have same := (exact_orders (d,q) (original_of_survivor sup)).symm.trans
      (FiveBothSemi.neg_block_order D pp.pos pa qm)
    change d=p at same
    exact catalog_cases D big h13 pp hi pa (same ▸ row)
  · have sf := (seed_squarefree D).squarefree_of_dvd ((block_dvd pp.pos).trans (binary_lift D pa))
    have v := block_mod_eight p (pp.odd_of_ne_two (by omega)) pp.squarefree
    have many := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (show 2≤block p by omega)).mp
      (fun h => comp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨sf,h⟩))
    have all : large (block p).primeFactors billionThreshold=(block p).primeFactors := by
      apply filter_true_of_mem
      intro q qm
      by_contra! small
      exact sm ⟨q,qm,small⟩
    have inc := family_inclusion D pp pa (by omega : 3<p)
    rw [all] at inc
    exact (show 2≤(block p).primeFactors.card from one_lt_card_iff_nontrivial.mpr many).trans (card_le_card inc)

theorem only_prime_block {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (hi : 7<p)
    (few : (orderFamily n S p).card≤1) :
    (block p).Prime ∧ 5∣p-2 ∧ ¬25∣p-2 ∧ n.factorization 11≠2 := by
  have prime : (block p).Prime := by
    by_contra bad
    have h := family_of_composite D big h13 pp pa hi bad
    omega
  obtain ⟨_,_,five,n25⟩ := prime_block_shift D pp pa prime
  exact ⟨prime,five,n25,fun h => (by omega : p≠7) ((prime_block_only_seven D big h13 h pp pa).mp prime)⟩
end FivePrimeComplements
#print axioms FivePrimeComplements.family_of_composite
#print axioms FivePrimeComplements.only_prime_block
