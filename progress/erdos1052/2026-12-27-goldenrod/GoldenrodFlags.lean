import GoldenrodData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

def gldOuter (G : Finset ℕ) : ℚ :=
  (flbRate^21 * (eutTail * cinPair true * ∏ q ∈ flbD, flbW q)) /
    (csmU false * ∏ q ∈ G, flbW q)

def gldBinary (j : EybMode) (G : Finset ℕ) : ℚ :=
  (fgpTail j * ∏ q ∈ G, eybY j q) / (1+1/2^30)

def gldFlagOk (g : GldFree) (G : Finset ℕ) : Prop :=
  gerRep g.o g.od (gldOuter G) ∧
  gerRep g.b0 g.d0 (gldBinary .primary G) ∧
  gerRep g.b1 g.d1 (gldBinary .secondary G) ∧
  gerRep g.b2 g.d2 (gldBinary .tertiary G)

instance gldFlagDec (g : GldFree) (G : Finset ℕ) : Decidable (gldFlagOk g G) := by
  unfold gldFlagOk
  infer_instance

theorem gld_flags : ∀ z ∈ gldFlags.zip gldKeys, gldFlagOk z.1 z.2 := by decide +kernel

theorem gld_keys : ∀ G ∈ fgpFree.powerset, G ∈ (gldFlags.zip gldKeys).map Prod.snd :=
  by decide +kernel

theorem gld_pick {G : Finset ℕ} (sub : G ⊆ fgpFree) :
    ∃ g ∈ gldFlags, gldFlagOk g G := by
  obtain ⟨z, hit, rfl⟩ := List.mem_map.mp (gld_keys G (mem_powerset.mpr sub))
  have eq : (gldFlags.zip gldKeys).map Prod.fst = gldFlags := by rfl
  have m : z.1 ∈ (gldFlags.zip gldKeys).map Prod.fst := List.mem_map.mpr ⟨z, hit, rfl⟩
  rw [eq] at m
  exact ⟨z.1, m, gld_flags z hit⟩

#print axioms gld_flags
#print axioms gld_keys
#print axioms gld_pick

end FiveSeedForest
