import FiveNoFiveCofinalOrdinaryRootSources

namespace FiveDirectCount

open FiveNoFive FiveSeedForest Finset

theorem cofinal_root_lt_smooth {P : ℕ → Finset ℕ → Prop}
    {S₀ : Finset ℕ} {U : Set ℕ} {q : ℕ} (data : ∀ n S, P n S → Data n S)
    (fixed : ∀ n S, P n S → S=S₀)
    (cofinal : cofinalMembershipPattern P oddComponents U)
    (root : q∈ordinaryLimitRoots U) :
    q<cofinalRootSmooth S₀ U q := by
  classical
  obtain ⟨qU,qp,q2,_⟩ := root
  have candidate : q∈cofinalRootCandidates U q :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self q),qU,qp,q2⟩
  have present : q∈cofinalRootForest U q :=
    mem_filter.mpr ⟨candidate,q,candidate,dvd_refl _,Relation.ReflTransGen.refl⟩
  have qpos : (0:ℚ)<q := by exact_mod_cast qp.pos
  have growth : 1+(1:ℚ)/q ≤ abundance (cofinalRootForest U q) := by
    have inc : ({q}:Finset ℕ)⊆cofinalRootForest U q :=
      singleton_subset_iff.mpr present
    have bound := prod_le_prod_of_subset_of_one_le inc
      (f:=fun p : ℕ => (1:ℚ)+1/p)
      (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
    simpa only [abundance,prod_singleton] using bound
  have positive : (q:ℚ)<(cofinalRootSmooth S₀ U q:ℚ) := by
    rw [←cofinal_root_smooth_ratio data fixed cofinal qU qp]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left ((lt_add_of_pos_right (1:ℚ) (by positivity)).trans_le growth) qpos
  exact_mod_cast positive

/-- In an unbounded family, either infinitely many stable roots have
summable relative excess in their smooth forest product, or there is an
infinite ascending chain of ordinary suppliers. -/
theorem unbounded_smooth_roots_or_ordinary_chain {P : ℕ → Finset ℕ → Prop}
    {S₀ : Finset ℕ} (data : ∀ n S, P n S → Data n S)
    (fixed : ∀ n S, P n S → S=S₀)
    (four : ∀ n S, P n S → ∀ b∈S, b≠11 → 4∣n.factorization b)
    (unbounded : ∀ A, ∃ n S, P n S ∧ A≤padicValNat 2 n) :
    ∃ U : Set ℕ, cofinalMembershipPattern P oddComponents U ∧
      ((ordinaryLimitRoots U).Infinite ∧
        (∀ q∈ordinaryLimitRoots U, q<cofinalRootSmooth S₀ U q) ∧
        (∀ J : Finset ℕ, (J:Set ℕ)⊆ordinaryLimitRoots U →
          (∑ q∈J, ((cofinalRootSmooth S₀ U q:ℚ)/(q:ℚ)-1))≤1) ∨
        ∃ chain : ℕ → ℕ, StrictMono chain ∧
          (∀ i, chain i∈U ∧ (chain i).Prime) ∧ ∀ i, chain i∣chain (i+1)+1) := by
  obtain ⟨U,I,profile,_,_,options⟩ := unbounded_repeat_source_alternatives data fixed four unbounded
  have components : cofinalMembershipPattern P oddComponents U := by
    intro F A
    obtain ⟨n,S,hP,high,agree,_⟩ := profile F ∅ A (by simp)
    exact ⟨n,S,hP,high,agree⟩
  refine ⟨U,components,?_⟩
  have fromRoots (many : (ordinaryLimitRoots U).Infinite) :
      (ordinaryLimitRoots U).Infinite ∧
        (∀ q∈ordinaryLimitRoots U, q<cofinalRootSmooth S₀ U q) ∧
        (∀ J : Finset ℕ, (J:Set ℕ)⊆ordinaryLimitRoots U →
          (∑ q∈J, ((cofinalRootSmooth S₀ U q:ℚ)/(q:ℚ)-1))≤1) :=
    ⟨many, fun _ hq => cofinal_root_lt_smooth data fixed components hq,
      fun _ roots => cofinal_root_smooth_excess_sum data fixed components roots⟩
  rcases options with ⟨b,hb,many⟩|escaping|chain
  · apply Or.inl
    apply fromRoots
    apply many.mono
    rintro q ⟨_,qp,q2,qS,paid⟩
    exact repeatProfile_paid_prime_is_root data fixed profile hb qp q2 qS paid
  · exact Or.inl (fromRoots (escaping.mono (ordinary_escape_primes_are_roots S₀ U I)))
  · exact Or.inr chain

#print axioms cofinal_root_lt_smooth
#print axioms unbounded_smooth_roots_or_ordinary_chain

end FiveDirectCount
