import Jonquil41Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

def jctOuter (G : Finset ℕ) : ℚ :=
  (hbwRate^15 * (hthTail 10 20 * ∏ q ∈ hbwD, hbwW q)) /
    (csmU false * ∏ q ∈ G, hbwW q)

def jctBinary (G : Finset ℕ) : ℚ :=
  (hyrTail * ∏ q ∈ G, hlbY q) / (1+1/2^30)

def jctFlagOk (g : JctFree) (G : Finset ℕ) : Prop :=
  jbrRep g.o g.od (jctOuter G) ∧
  jbrRep g.b0 g.d0 (jctBinary G)

instance jctFlagDec (g : JctFree) (G : Finset ℕ) : Decidable (jctFlagOk g G) := by
  unfold jctFlagOk
  infer_instance

theorem jct_flags : ∀ z ∈ jctFlags.zip jctKeys, jctFlagOk z.1 z.2 := by decide +kernel

theorem jct_keys : ∀ G ∈ hyrFree.powerset, G ∈ (jctFlags.zip jctKeys).map Prod.snd :=
  by decide +kernel

theorem jct_pick {G : Finset ℕ} (sub : G ⊆ hyrFree) :
    ∃ g ∈ jctFlags, jctFlagOk g G := by
  obtain ⟨z, hit, rfl⟩ := List.mem_map.mp (jct_keys G (mem_powerset.mpr sub))
  have eq : (jctFlags.zip jctKeys).map Prod.fst = jctFlags := by rfl
  have m : z.1 ∈ (jctFlags.zip jctKeys).map Prod.fst := List.mem_map.mpr ⟨z, hit, rfl⟩
  rw [eq] at m
  exact ⟨z.1, m, jct_flags z hit⟩

#print axioms jct_flags
#print axioms jct_keys
#print axioms jct_pick

end FiveSeedForest
