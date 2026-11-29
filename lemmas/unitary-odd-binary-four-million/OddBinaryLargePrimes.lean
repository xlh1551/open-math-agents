import OddBinaryFourMillion
import OddBinaryLargeOrderCounts
namespace OddBinaryIndices
open OddBinarySources EvenFiveSource FourEightSupplier
section
variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
include h hs mo

theorem exceptional_iff : 1942153∣2^(padicValNat 2 n)+1 ↔ 80923∣padicValNat 2 n :=
  ⟨exceptional_index h hs mo,fun dv => (by decide +kernel : 1942153∣2^80923+1).trans
    (OddFiveSeeds.odd_divisor_seed (b:=2) mo dv)⟩

theorem large_at_every_index {d : ℕ} (dd : d∣padicValNat 2 n) (big : 1<d) :
    ∃ q∈largeBinary n, orderOf (2:ZMod q)=2*d :=
  one_large_each h hs mo (fun _ => below_four_million h hs mo) dd big

theorem binary_large_count : binaryWeight n ≤ (largeBinary n).card :=
  weight_of_shortlist h hs mo (fun _ => below_four_million h hs mo)

theorem binary_large_size : 4000001^(binaryWeight n)≤n := by
  have sub : largeBinary n ⊆ n.primeFactors := Finset.filter_subset _ _
  have div := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans (Nat.prod_primeFactors_dvd n)
  calc
    _ ≤ 4000001^(largeBinary n).card := Nat.pow_le_pow_right (by decide) (binary_large_count h hs mo)
    _ = ∏ _q∈largeBinary n,4000001 := by simp
    _ ≤ ∏ q∈largeBinary n,q := Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2.1)
    _ ≤ _ := Nat.le_of_dvd h.2 div

theorem large_joint_count (four : n.factorization 5%8=4) :
    binaryWeight n + weight n ≤ (n.primeFactors.filter (fun q => 4000000<q)).card := by
  have g := full_graph h hs mo (dvd_refl _)
  have cl := closed_simple h hs (fun p mem dv => (g.noThree mem dv).elim)
    (show 16≤padicValNat 2 n by have := odd_exponent_lower_bound h hs mo;omega)
    (show 16≤n.factorization 5 by have := large_quinary_exponent h hs mo;omega) four
  have pair := (EvenFiveOrders.squarefree_pair h hs (j:=padicValNat 2 n) (k:=1)
    (by simp) (by decide) (by have := Nat.odd_iff.mp mo;omega)).1
  have dis : Disjoint (largeBinary n) (largeSeeds n) := by
    apply Finset.disjoint_left.mpr
    intro q a b
    obtain ⟨orig,_,qd⟩ := Finset.mem_filter.mp a
    obtain ⟨_,_,qe⟩ := Finset.mem_filter.mp b
    rw [Nat.add_comm 1] at qe
    exact (Nat.squarefree_iff_prime_squarefree.mp pair _ (Nat.prime_of_mem_primeFactors orig)) (Nat.mul_dvd_mul qd qe)
  have sub : largeBinary n∪largeSeeds n ⊆ n.primeFactors.filter (fun q => 4000000<q) := by
    intro p mem
    rcases Finset.mem_union.mp mem with a|b
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1,(Finset.mem_filter.mp a).2.1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp b).1,(Finset.mem_filter.mp b).2.1⟩
  exact (Nat.add_le_add (binary_large_count h hs mo) (weighted_count h hs four cl)).trans
    ((Finset.card_union_of_disjoint dis) ▸ Finset.card_le_card sub)

theorem large_joint_size (four : n.factorization 5%8=4) : 4000001^(binaryWeight n+weight n)≤n := by
  let A := n.primeFactors.filter (fun q => 4000000<q)
  have sub : A ⊆ n.primeFactors := Finset.filter_subset _ _
  have div := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans (Nat.prod_primeFactors_dvd n)
  calc
    _ ≤ 4000001^A.card := Nat.pow_le_pow_right (by decide) (large_joint_count h hs mo four)
    _ = ∏ _q∈A,4000001 := by simp
    _ ≤ ∏ q∈A,q := Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2)
    _ ≤ _ := Nat.le_of_dvd h.2 div
end
end OddBinaryIndices
