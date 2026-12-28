import Mimosa53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- Fixed factors for a free selection, before inserting the vector's
ratio, dyadic index and premium. -/
def mmxOuter (b : Bool) (G : Finset ℕ) : ℚ :=
  (lrwRate^(if b then 22 else 16) *
    (hthTail 11 23 * cinPair b * ∏ q ∈ lrwSet b, lrwW q)) /
  (csmU b * ∏ q ∈ G, lrwW q)

def mmxBinary (G : Finset ℕ) : ℚ :=
  (lotTail * ∏ q ∈ G, llbY q) / (1+1/2^30)

def mmxFlagOk (b : Bool) (g : MmxFree) : Prop :=
  gerRep g.o g.od (mmxOuter b g.keys.toFinset) ∧
  gerRep g.a g.ad (mmxBinary g.keys.toFinset)

instance mmxFlagDec (b : Bool) (g : MmxFree) : Decidable (mmxFlagOk b g) := by
  unfold mmxFlagOk
  infer_instance

theorem mmx_flags (b : Bool) : ∀ g ∈ mmxFlags b, mmxFlagOk b g := by
  cases b <;> decide +kernel

theorem mmx_keys (b : Bool) :
    ∀ G ∈ (lotFreeOf b).powerset, G ∈ (mmxFlags b).map (fun g => g.keys.toFinset) := by
  cases b <;> decide +kernel

theorem mmx_pick {b : Bool} {G : Finset ℕ} (sub : G ⊆ lotFreeOf b) :
    ∃ g ∈ mmxFlags b, g.keys.toFinset = G ∧ mmxFlagOk b g := by
  obtain ⟨g, hit, eq⟩ := List.mem_map.mp (mmx_keys b G (mem_powerset.mpr sub))
  exact ⟨g, hit, eq, mmx_flags b g hit⟩

theorem mmx_group {b : Bool} {h : ChvVector} {A : List ℕ} (mem : A ∈ mmxMasks b h) :
    ∃ M, (h,M) ∈ mmxGroups b ∧ A ∈ M := by
  obtain ⟨⟨v,M⟩, hit, sub⟩ := List.mem_flatMap.mp mem
  change A ∈ (if v = h then M else []) at sub
  split at sub
  · subst v
    exact ⟨M, hit, sub⟩
  simp at sub

#print axioms mmx_flags
#print axioms mmx_keys
#print axioms mmx_pick
#print axioms mmx_group

end FiveSeedForest
