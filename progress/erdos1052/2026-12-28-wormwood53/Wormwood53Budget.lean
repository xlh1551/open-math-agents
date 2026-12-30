import Wormwood53Keys

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S H T : Finset ℕ}

/-- Charge exactly the fixed keys even when an additional selected
key is present. The optional key stays in the residual forest. -/
theorem wmw_cap (sub : H ⊆ T) (keys : wmwKeys ⊆ H)
    (vector : chvVector T 53 = tmxH50.1) : valCap false wmwKeys H := by
  intro s sm
  have cut := tus_charge sub s
  have sum := tus_charge keys s
  have pr : ∀ p ∈ crlLabels 53, p.Prime := by decide
  have pos : 0 < ∏ q ∈ wmwKeys, (q+1) := prod_pos (fun _ _ => Nat.succ_pos _)
  have low : fmtGet tmxH50.1 s - tulSpare false s ≤ charge wmwKeys s :=
    ((pr s sm).pow_dvd_iff_le_factorization pos.ne').mp
      (((tul_spent false).2 s sm).trans
        (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) wmw_keys.2.1))
  rw [←vector, fmt_get _ sm] at low
  unfold ulmRest
  omega

/-- A key left out of the pool has already been used in another
fixed shift. Its ordinary prime charge cannot recur. -/
theorem wmw_unused {p r : ℕ} (D : Data n S) (shape : S = crlLabels 53)
    (sub : H ⊆ ordinary n S) (keys : wmwKeys ⊆ H)
    (rm : r ∈ H \ wmwKeys) (pm : p ∈ wmwKeys)
    (pr : p.Prime) (ne : p ≠ 2) (dv : p ∣ r+1) : p ∈ wmwPool.toFinset := by
  by_contra absent
  obtain ⟨_, out, paid⟩ := wmw_keys.2.2.2 p pm
  obtain ⟨q, qm, hit⟩ := paid absent
  obtain ⟨inside, away⟩ := mem_sdiff.mp rm
  have past : p ∣ shiftProduct H :=
    dv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) inside)
  have cap := vlt_charge D sub pr ne (by rwa [shape]) past
  exact away ((vlt_once pr inside dv cap).2 q (keys qm) hit ▸ qm)

#print axioms wmw_cap
#print axioms wmw_unused

end FiveSeedForest
