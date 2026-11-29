import OrdinaryComponentGap
namespace OrdinaryDyadicSupport
open Finset

def prefixBudget (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => let b := prefixBudget r i
           b*(2^(componentCutoff r (4*b))+2)

private theorem cutoff_mono {r D E : ℕ} (h : D≤E) : componentCutoff r D≤componentCutoff r E := by
  unfold componentCutoff uniformCutoff
  dsimp only
  gcongr

/-- In the entire family with at most r repeated odd prime factors, the k-th
smallest unitary component is uniformly bounded as soon as it exists. -/
theorem bounded_components {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rank : (repeatedSupport n).card ≤ r) (k : ℕ) (size : k≤(components n).card) :
    ∃S⊆components n,S.card=k ∧ prefixNumerator S ≤ prefixBudget r k := by
  classical
  induction k with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [prefixNumerator,prefixBudget]⟩
  | succ k ih =>
    obtain ⟨S,sub,sc,bu⟩ := ih (by omega)
    have more : (components n \ S).Nonempty := by
      apply Finset.card_pos.mp
      rw [card_sdiff_of_subset sub,sc]
      omega
    obtain ⟨p,mem,le⟩ := next_component hn rank sub more
    obtain ⟨pm,ps⟩ := mem_sdiff.mp mem
    refine ⟨insert p S,insert_subset pm sub,by rw [card_insert_of_notMem ps,sc],?_⟩
    have cut := cutoff_mono (r:=r) (Nat.mul_le_mul_left 4 bu)
    have inc := Nat.pow_le_pow_right (by decide : 0<2) cut
    have low : p+1≤2^(componentCutoff r (4*prefixBudget r k))+2 := by omega
    change (∏q∈insert p S,(q+1)) ≤ _
    rw [prod_insert ps]
    simpa only [prefixBudget,prefixNumerator,Nat.mul_comm] using Nat.mul_le_mul low bu

theorem bounded_order_statistic {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rank : (repeatedSupport n).card ≤ r) (size : k≤n.primeFactors.card) :
    k≤((components n).filter (fun q => q≤prefixBudget r k)).card := by
  have ct : (components n).card=n.primeFactors.card := card_image_of_injOn (component_injective n)
  obtain ⟨S,sub,eq,bu⟩ := bounded_components hn rank k (by rwa [ct])
  refine eq.ge.trans (card_le_card (s:=S) ?_)

  intro p pm
  apply mem_filter.mpr
  refine ⟨sub pm,?_⟩
  have d := dvd_prod_of_mem (fun q : ℕ => q+1) pm
  have pos : 0<prefixNumerator S := prod_pos (fun q _ => Nat.succ_pos _)
  have z := (Nat.le_of_dvd pos d).trans bu
  omega

#print axioms bounded_order_statistic
end OrdinaryDyadicSupport
