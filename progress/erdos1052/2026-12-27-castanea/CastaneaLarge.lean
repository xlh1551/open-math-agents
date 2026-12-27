import CastaneaSmall

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

-- Adapt the obstructions of FiveNoFiveLevels1, FiveNoFiveExtraLevels
-- and FiveNoFiveNewLevels to the two possible support labels.
theorem cst_41 (D : Data n S) (sm : 41 ∈ S) :
    256 ∣ n.factorization 41 := by
  have first := crd_cover D sm
  have h2 := cst_even D sm
  have h4 : 4 ∣ n.factorization 41 := cst_lift h2 (by decide : 29 ∣ 41^2+1)
    (cne_avoid D first (by decide) (by decide))
  have h8 : 8 ∣ n.factorization 41 := cst_lift h4 (by decide : 137 ∣ 41^4+1)
    (cne_avoid D first (by decide) (by decide))
  have h16 : 16 ∣ n.factorization 41 := cst_lift h8 (by decide : 234850742033 ∣ 41^8+1)
    (cne_avoid D first (by decide) (by decide))
  have h32 : 32 ∣ n.factorization 41 := by
    apply cst_lift h16 (by decide : 31879515457326527173216321 ∣ 41^16+1)
    intro hit
    obtain ⟨p0, x0⟩ := cne_jump D first cst_prime31879515457326527173216321 (by decide)
      hit
    obtain ⟨p1, x1⟩ := cne_jump D p0 cst_prime15939757728663263586608161 (by decide)
      (by rw [x0]; decide)
    obtain ⟨p2, x2⟩ := cne_jump D p1 (by norm_num : Nat.Prime 80761) (by decide)
      (by rw [x1]; decide)
    exact cne_avoid D p2 (v:=3671) (by decide) (by decide) (by rw [x2]; decide)
  have h64 : 64 ∣ n.factorization 41 := cst_lift h32 (by decide : 31468795771145892353 ∣ 41^32+1)
    (cne_avoid D first (by decide) (by decide))
  have h128 : 128 ∣ n.factorization 41 := by
    apply cst_lift h64 (by decide : 120577 ∣ 41^64+1)
    intro hit
    obtain ⟨p0, x0⟩ := cne_jump D first (by norm_num : Nat.Prime 120577) (by decide)
      hit
    obtain ⟨p1, x1⟩ := cne_jump D p0 (by norm_num : Nat.Prime 60289) (by decide)
      (by rw [x0]; decide)
    exact cne_avoid D p1 (v:=5) (by decide) (by decide) (by rw [x1]; decide)
  exact cst_lift h128 (by decide : 257 ∣ 41^128+1)
    (cne_avoid D first (by decide) (by decide))

theorem cst_53 (D : Data n S) (sm : 53 ∈ S) :
    256 ∣ n.factorization 53 := by
  have first := crd_cover D sm
  have h2 := cst_even D sm
  have h4 : 4 ∣ n.factorization 53 := cst_lift h2 (by decide : 5 ∣ 53^2+1)
    (cne_avoid D first (by decide) (by decide))
  have h8 : 8 ∣ n.factorization 53 := cst_lift h4 (by decide : 232073 ∣ 53^4+1)
    (cne_avoid D first (by decide) (by decide))
  have h16 : 16 ∣ n.factorization 53 := by
    apply cst_lift h8 (by decide : 31129845205681 ∣ 53^8+1)
    intro hit
    obtain ⟨p0, x0⟩ := cne_jump D first cst_prime31129845205681 (by decide)
      hit
    obtain ⟨p1, x1⟩ := cne_jump D p0 (by norm_num : Nat.Prime 5743) (by decide)
      (by rw [x0]; decide)
    exact cne_avoid D p1 (v:=359) (by decide) (by decide) (by rw [x1]; decide)
  have h32 : 32 ∣ n.factorization 53 := cst_lift h16 (by decide : 136593761 ∣ 53^16+1)
    (cne_avoid D first (by decide) (by decide))
  have h64 : 64 ∣ n.factorization 53 := cst_lift h32 (by decide : 3283525959862263846587393 ∣ 53^32+1)
    (cne_avoid D first (by decide) (by decide))
  have h128 : 128 ∣ n.factorization 53 := by
    apply cst_lift h64 (by decide : 72577 ∣ 53^64+1)
    intro hit
    obtain ⟨p0, x0⟩ := cne_jump D first (by norm_num : Nat.Prime 72577) (by decide)
      hit
    exact cne_avoid D p0 (v:=3299) (by decide) (by decide) (by rw [x0]; decide)
  exact cst_lift h128 (by decide : 257 ∣ 53^128+1)
    (cne_avoid D first (by decide) (by decide))

#print axioms cst_41
#print axioms cst_53

end FiveSeedForest
