import Vinca53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n p r : ℕ} {S W K L Z H : Finset ℕ} {b : Bool}

/-- A prime with charge at most one cannot occur twice in the shifts,
either in one shift or in two different shifts. -/
theorem vlt_once (pr : p.Prime) (rm : r ∈ W) (dv : p ∣ r+1)
    (one : charge W p ≤ 1) :
    ¬p^2 ∣ r+1 ∧ ∀ t ∈ W, p ∣ t+1 → t = r := by
  have pos : 0 < shiftProduct W := prod_pos fun _ _ => Nat.succ_pos _
  have no : ¬p^2 ∣ shiftProduct W := by
    intro hit
    have bound : 2 ≤ charge W p := (pr.pow_dvd_iff_le_factorization pos.ne').mp hit
    omega
  refine ⟨fun hit => no (hit.trans (dvd_prod_of_mem (fun q : ℕ => q+1) rm)), ?_⟩
  intro t tm dv'
  by_contra miss
  have ep : t ∈ W.erase r := mem_erase.mpr ⟨miss,tm⟩
  apply no
  rw [sq, shiftProduct, ←mul_prod_erase _ _ rm]
  exact mul_dvd_mul dv (dv'.trans (dvd_prod_of_mem (fun q : ℕ => q+1) ep))

theorem vlt_charge (D : Data n S) (sub : W ⊆ ordinary n S)
    (pr : p.Prime) (ne : p ≠ 2) (out : p ∉ S) (dv : p ∣ shiftProduct W) :
    charge W p ≤ 1 := by
  have div : shiftProduct W ∣ 2*n := by
    simpa only [one_mul] using seed_shiftProduct_dvd D (one_dvd _) sub
  have pos : 0 < shiftProduct W := prod_pos fun _ _ => Nat.succ_pos _
  have upper := (Nat.factorization_le_iff_dvd pos.ne'
    (mul_ne_zero (by decide : 2 ≠ 0) D.perfect.2.ne')).mpr div p
  have two : ¬p ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) D.perfect.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd two, zero_add,
    simple D pr ne (to_n pr ne (dv.trans div)) out] at upper
  exact upper

/-- Initially remove the selected keys. The available pool consists
of these keys and any superset of the residual labels. -/
theorem vlt_start (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S K)
    (cap : valCap b L H) (sub : K ⊆ H) (allow : valZ L K ⊆ Z) :
    vncRoom (K \ L) ((K ∩ L) ∪ Z) := by
  intro r rm p pr ne dv
  have hit : p ∣ shiftProduct (K \ L) :=
    dv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) rm)
  have inside : K \ L ⊆ ordinary n S :=
    fun _ h => mem_of_mem_erase (C.1 (mem_sdiff.mp h).1)
  by_cases paid : p ∈ S
  · have pm : p ∈ crlLabels 53 := shape ▸ paid
    have pos : 0 < shiftProduct (K \ L) := prod_pos fun _ _ => Nat.succ_pos _
    have used : p ∈ valZ L K := mem_filter.mpr
      ⟨pm, pr.factorization_pos_of_dvd pos.ne' hit⟩
    have once : charge (K \ L) p ≤ 1 := by
      change ulmRest L K p ≤ 1
      rw [val_unit cap sub p pm, if_pos used]
    exact ⟨Or.inr (mem_union_right _ (allow used)), vlt_once pr rm dv once⟩
  have km := chr_child D C (mem_sdiff.mp rm).1 pr ne paid dv
  refine ⟨?_, vlt_once pr rm dv (vlt_charge D inside pr ne paid hit)⟩
  by_cases sel : p ∈ L
  · exact Or.inr (mem_union_left _ (mem_inter.mpr ⟨km,sel⟩))
  exact Or.inl (mem_sdiff.mpr ⟨km,sel⟩)

theorem vlt_complement (cap : valCap b L H) (sub : K ⊆ H) :
    valZ L (H \ K) ⊆ valBudget b \ valZ L K := by
  intro p pm
  refine mem_sdiff.mpr ⟨val_sub cap sdiff_subset pm, ?_⟩
  intro hit
  obtain ⟨mem, left⟩ := mem_filter.mp hit
  have right := (mem_filter.mp pm).2
  have sum := ulm_add sub L p
  have one := val_unit cap (Subset.refl H) p mem
  split at one <;> omega

#print axioms vlt_once
#print axioms vlt_charge
#print axioms vlt_start
#print axioms vlt_complement

end FiveSeedForest
