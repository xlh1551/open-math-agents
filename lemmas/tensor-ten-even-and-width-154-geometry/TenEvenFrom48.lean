import TenStage1
import TenCompact48
namespace TenEvenFrom48
open TenStageArithmetic FriedlandRegularGrowth FriedlandRegularGrowth.CriticalTensor FriedlandRegularGrowth.TensorFixedSlice Arxiv.«0805.3777»

theorem even_frontier (m : ℕ) (hm : 10≤m) (ev : m%2=0) {ds : List ℕ} (fmt : [10,m,m+1].Perm ds) :
    ∃g, IsGenericRank ds g ∧ expected 10 m≤g ∧ g≤expected 10 m+1 ∧ (m<154 → g=expected 10 m) := by
  by_cases early : m<48
  · obtain ⟨g,hg,lb,_,close⟩ := TenStage1.frontier m hm fmt
    have eq := close early
    exact ⟨g,hg,lb,by omega,fun _ => eq⟩
  let t := (m-48)/2
  have eq : 48+2*t=m := by dsimp [t];omega
  obtain ⟨g,hg,lb,ub⟩ := TenAnchorGrowth.extend (ds:=ds) (by decide : 7≤10) (by decide : 10≤48)
    (by decide : expected 10 48=224) TenCompact48.spans t (by simpa only [eq] using fmt)
  rw [eq] at lb
  have lo := TenAnchorGrowth.ten_dimension_lower m
  refine ⟨g,hg,lb,by omega,?_⟩
  intro small
  have checkRange : ∀ (j : Fin 154), (48 ≤ j.val) → (j.val % 2 = 0) → (224 + 10 * ((j.val - 48) / 2) = expected 10 j.val) := by decide +kernel
  exact le_antisymm (ub.trans_eq (checkRange ⟨m,small⟩ (show 48 ≤ m by omega) ev)) lb
end TenEvenFrom48
#print axioms TenEvenFrom48.even_frontier
