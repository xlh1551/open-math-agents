import FiveNoFiveSquarefreeSuppliers
namespace FiveNoFive
open Finset

theorem squarefree_index_count {a : ℕ} (nz : a≠0) :
    (nontrivialSquarefreeDivisors a).card+1=2^a.primeFactors.card := by
  classical
  let T := a.divisors.filter Squarefree
  have pos : 1∈T := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩,squarefree_one⟩
  have cnt := Nat.sum_divisors_filter_squarefree (α:=ℕ) (f:=fun _ => 1) nz
  rw [Nat.factors_eq] at cnt
  have eq : T.card=2^a.primeFactors.card := by simpa [T] using cnt
  exact (card_erase_add_one pos).trans eq

theorem suppliers_valuation_budget {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (mode : 13∣n ∨ S={11,17,19,53,79}) :
    2^(padicValNat 2 n).primeFactors.card ≤ 1 + ∑z∈S.filter (fun z => z%3=2),n.factorization z := by
  let R := S.filter (fun z => z%3=2)
  let T (z : ℕ) := (ordinary n S).filter (fun q => z∣q+1)
  have sub : directedSuppliers n S ⊆ R.biUnion T := by
    intro q qm
    obtain ⟨ord,_,_,z,zm,zr,dv⟩ := mem_filter.mp qm
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨zm,zr⟩,mem_filter.mpr ⟨ord,dv⟩⟩
  have per (z : ℕ) (zm : z∈R) : (T z).card ≤ n.factorization z := by
    have zs := (mem_filter.mp zm).1
    have zp := ((D.repeated z).mp zs).1
    rw [←all_repeated_ordinary_supply D mode zs]
    calc
      (T z).card = ∑_q∈T z,1 := card_eq_sum_ones _
      _ ≤ ∑q∈T z,(q+1).factorization z := sum_le_sum (fun q qm =>
        zp.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp qm).2)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have count := (count_squarefree_suppliers D).trans ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum per)))
  have res := D.residue
  have eq := squarefree_index_count (show padicValNat 2 n≠0 by omega)
  change _≤1+∑z∈R,n.factorization z
  omega

theorem many_large_suppliers {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    2^(padicValNat 2 n).primeFactors.card ≤ (large (directedSuppliers n S) 131071).card+2 := by
  let B := directedSuppliers n S
  let L := B.filter (fun p => p≤131071)
  have low : L.card ≤ 1 := by
    apply card_le_one.mpr
    have cases (q : ℕ) (qm : q∈L) : (q=43 ∧ 7∣padicValNat 2 n) ∨ (q=11923 ∧ 1987∣padicValNat 2 n) := by
      obtain ⟨oq,cut⟩ := mem_filter.mp qm
      obtain ⟨mem,_,bin,z,zm,_,zd⟩ := mem_filter.mp oq
      obtain ⟨pn,q2,_⟩ := mem_filter.mp mem
      rcases extended_binary_primes D big h13 (Nat.prime_of_mem_primeFactors pn) q2 cut bin with rfl|rfl|rfl
      · obtain ⟨zp,z2,_⟩ := (D.repeated z).mp zm
        have dd : z∣2^2 := zd
        exact (z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp (zp.dvd_of_dvd_pow dd))).elim
      · exact Or.inl ⟨rfl,(binary_43_iff D).mp bin⟩
      · exact Or.inr ⟨rfl,(binary_11923_iff D).mp bin⟩
    rintro p pm q qm
    rcases cases p pm with ⟨rfl,p7⟩|⟨rfl,p19⟩ <;> rcases cases q qm with ⟨rfl,q7⟩|⟨rfl,q19⟩
    · rfl
    · exact (exclusive_binary_indices D ⟨p7,q19⟩).elim
    · exact (exclusive_binary_indices D ⟨q7,p19⟩).elim
    · rfl
  have sum : L.card+(large B 131071).card=B.card := by
    simpa only [large,not_le] using card_filter_add_card_filter_not (s:=B) (fun q => q≤131071)
  have count : (nontrivialSquarefreeDivisors (padicValNat 2 n)).card≤B.card := count_squarefree_suppliers D
  have eq := squarefree_index_count (show padicValNat 2 n≠0 by omega)
  change _ ≤ (large B 131071).card+2
  omega

end FiveNoFive
#print axioms FiveNoFive.suppliers_valuation_budget
#print axioms FiveNoFive.many_large_suppliers
