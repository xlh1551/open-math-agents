import ExactNewSlice9M23
import TensorNineThinSix
namespace TensorSeedConsequences
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777» TensorUniformThinBorders
set_option maxHeartbeats 1200000 in
theorem nine_odd_range (m : ℕ) (hm : 9≤m) (odd : m%2=1)
    {ds : List ℕ} (p : [9,m,m+1].Perm ds) :
    (∃ g, IsGenericRank ds g ∧ expected 9 m ≤ g ∧ g ≤ expected 9 m+1) ∧
    (m ≤ 49 → IsGenericRank ds (expected 9 m)) := by
  by_cases h : m<23
  · have hex := nine_exact_range m hm (Or.inl h) p
    exact ⟨⟨_,hex,le_rfl,by omega⟩,fun _ => hex⟩
  let t := (m-23)/2
  have ht : 23+2*t=m := by dsimp [t]; omega
  have hp : [9,23+2*t,23+2*t+1].Perm ds := by simpa only [ht] using p
  obtain ⟨g,hg,lo,hi,gap⟩ := upper_9_23 t hp
  rw [ht] at lo gap
  refine ⟨⟨g,hg,lo,gap⟩,?_⟩
  intro h49
  have eqs : ∀ k : Fin 14, expected 9 (23+2*k.val) = 92+9*k.val := by decide +kernel
  have he := eqs ⟨t,by omega⟩
  change expected 9 (23+2*t) = 92+9*t at he
  rw [ht] at he
  have eq : g=expected 9 m := by omega
  simpa only [eq] using hg
theorem nine_exact_through_thirty_one (m : ℕ) (hm : 9≤m) (h : m≤31)
    {ds : List ℕ} (p : [9,m,m+1].Perm ds) : IsGenericRank ds (expected 9 m) := by
  by_cases even : m%2=0
  · exact nine_exact_range m hm (Or.inr ⟨even,by omega⟩) p
  · exact (nine_odd_range m hm (by omega) p).2 (by omega)
#print axioms nine_odd_range
#print axioms nine_exact_through_thirty_one
end TensorSeedConsequences
