import UniformFivePartners

namespace UniformFive
open EvenFiveSource FermatSuccessor

private theorem quinary_simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (pm : p∈quinary n) : p∈simple n :=
  (uniform_roots h hs).1 (Finset.mem_union_right _ pm)

private theorem quinary_not_pure {n p : ℕ} (empty : exceptionalRoots (n.factorization 5)=∅)
    (pm : p∈quinary n) : p∉pureLeaves n := by
  intro leaf
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase pm)
  have mem := exceptional_iff.mpr ⟨pp,dv,_,(Finset.mem_filter.mp leaf).2⟩
  rw [empty] at mem
  exact Finset.notMem_empty _ mem

/-- For every parity of m and e, at least two powers of two are required per
odd five-seed prime and one per simple binary-seed prime in this range. -/
theorem all_exponent_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (cap : n.factorization 5≤2101250) :
    2*(quinary n).card+((binary n).erase 5).card≤padicValNat 2 n := by
  classical
  let A := quinary n
  let B := (binary n).erase 5
  have empty := empty_quinary h hs cap
  obtain ⟨f,inj,spec⟩ := uniform_matching h hs
  have sub : A \ heavy n ⊆ (simple n \ heavy n) \ pureLeaves n := by
    intro p pm
    obtain ⟨pa,nh⟩ := Finset.mem_sdiff.mp pm
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨quinary_simple h hs pa,nh⟩,quinary_not_pure empty pa⟩
  have count : (A \ heavy n).card≤(outsideRoots n).card :=
    Finset.card_le_card_of_injOn f (fun p hp => (spec p (sub hp)).1) (inj.mono (fun _ hp => sub hp))
  have cover : A ⊆ (A \ heavy n) ∪ heavy n := by
    intro p pm
    by_cases ph : p∈heavy n
    · exact Finset.mem_union_right _ ph
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨pm,ph⟩)
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  obtain ⟨inside,disj⟩ := uniform_roots h hs
  have room := Finset.card_sdiff_add_card_eq_card inside
  change (outsideRoots n).card+(B∪A).card=(simple n).card at room
  rw [Finset.card_union_of_disjoint disj] at room
  change (outsideRoots n).card+(B.card+A.card)=(simple n).card at room
  have total := extra_two_cost h hs
  change 2*A.card+B.card≤_
  omega

/-- If e is even, every odd prime of 5^e+1 itself has a distinct smaller
partner, for every two-exponent m. -/
theorem even_quinary_matching {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (cap : n.factorization 5≤2101250)
    (ev : Even (n.factorization 5)) :
    ∃ f : ℕ → ℕ, Set.InjOn f (quinary n) ∧
      ∀ p∈quinary n, f p∈outsideRoots n ∧ f p∣p+1 ∧ f p<p := by
  have empty := empty_quinary h hs cap
  obtain ⟨f,inj,spec⟩ := uniform_matching h hs
  have sub : quinary n ⊆ (simple n \ heavy n) \ pureLeaves n := by
    intro p pm
    obtain ⟨p2,ma⟩ := Finset.mem_erase.mp pm
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp ma
    obtain ⟨k,eq⟩ := even_iff_two_dvd.mp ev
    have seed : p∣(5^k)^(2^1)+1 := by rw [eq,Nat.mul_comm 2 k,pow_mul] at dv;exact dv
    obtain ⟨j,r⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 seed
    change p=j*4+1 at r
    have nh : p∉heavy n := by intro hit; have := (Finset.mem_filter.mp hit).2;omega
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨quinary_simple h hs pm,nh⟩,quinary_not_pure empty pm⟩
  exact ⟨f,inj.mono (fun _ hp => sub hp),fun p pm => spec p (sub pm)⟩

end UniformFive
