import FormalConjectures.ErdosProblems.«1189»
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos1189.Enumeration

private def representative (z : ℤ) (d : ℕ) (hd : 0 < d) : Fin d :=
  ⟨(z % (d:ℤ)).toNat, by
    have lo := Int.emod_nonneg z (b := (d:ℤ)) (by exact_mod_cast hd.ne')
    have hi := Int.emod_lt_of_pos z (b := (d:ℤ)) (by exact_mod_cast hd)
    omega⟩

private theorem representative_congr (z : ℤ) (d : ℕ) (hd : 0 < d) :
    (((representative z d hd).val : ℕ) : ℤ) ≡ z [ZMOD (d:ℤ)] := by
  change (((z % (d:ℤ)).toNat : ℤ)) ≡ z [ZMOD (d:ℤ)]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hd.ne'))]
  exact Int.mod_modEq _ _

/-- A finite search over a choice of one residue for each modulus and one common period. -/
def covers (M : Finset ℕ) : Bool :=
  decide ((∀ m ∈ M, 1 < m) ∧
    ∃ a : (m : M) → Fin m.val, ∀ z : Fin (M.lcm id),
      ∃ m : M, (z.val : ℤ) ≡ (a m).val [ZMOD (m.val : ℤ)])

theorem covers_iff (M : Finset ℕ) : covers M = true ↔ IsCoveringSet M := by
  unfold covers IsCoveringSet
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨good,a,coverage⟩
    refine ⟨good,fun m => if hm : m ∈ M then ((a ⟨m,hm⟩).val : ℤ) else 0,?_⟩
    intro z
    have hL : 0 < M.lcm id := Nat.pos_of_ne_zero
      (Finset.lcm_ne_zero_iff.mpr (fun m hm => by have := good m hm; change m ≠ 0; omega))
    obtain ⟨m,hm⟩ := coverage (representative z _ hL)
    refine ⟨m.val,m.property,?_⟩
    simp only [dif_pos m.property]
    have dvd : (m.val : ℤ) ∣ ((M.lcm id : ℕ) : ℤ) := by
      exact_mod_cast (Finset.dvd_lcm (f := id) m.property)
    exact ((representative_congr z _ hL).symm.of_dvd dvd).trans hm
  · rintro ⟨good,a,coverage⟩
    have pos (m : M) : 0 < m.val := Nat.zero_lt_of_lt (good _ m.property)
    refine ⟨good,fun m => representative (a m.val) _ (pos m),?_⟩
    intro z
    obtain ⟨m,hm,hz⟩ := coverage z.val
    exact ⟨⟨m,hm⟩,hz.trans (representative_congr _ _ _).symm⟩

/-- Test irreducibility by checking all proper subsets. -/
def irreducible (M : Finset ℕ) : Bool :=
  covers M && decide (∀ N ∈ M.powerset, N ≠ M → ¬ covers N = true)

theorem irreducible_iff (M : Finset ℕ) :
    irreducible M = true ↔ IsIrreducibleCoveringSet M := by
  simp only [irreducible, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_powerset,
    covers_iff, IsIrreducibleCoveringSet]
  constructor
  · rintro ⟨h,hN⟩
    exact ⟨h, fun N proper => hN N proper.le proper.ne⟩
  · rintro ⟨h,hN⟩
    exact ⟨h, fun N sub ne => hN N (ssubset_of_subset_of_ne sub ne)⟩

/-- Count eligible subsets of the moduli from 2 through B. -/
def countUpTo (B k : ℕ) : ℕ :=
  (((Finset.Icc 2 B).powersetCard k).filter (fun M => irreducible M)).card

theorem count_eq (B k : ℕ)
    (bound : ∀ M : Finset ℕ, IsIrreducibleCoveringSet M → M.card = k → ∀ m ∈ M, m ≤ B) :
    irreducibleCount k = countUpTo B k := by
  unfold irreducibleCount countUpTo
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext M
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
    irreducible_iff]
  constructor
  · rintro ⟨irr,hk⟩
    exact ⟨⟨fun m hm => Finset.mem_Icc.mpr ⟨irr.1.1 m hm, bound M irr hk m hm⟩,hk⟩,irr⟩
  · rintro ⟨⟨_,hk⟩,irr⟩
    exact ⟨irr,hk⟩

theorem countUpTo_le (B k : ℕ) : countUpTo B k ≤ (B-1).choose k := by
  unfold countUpTo
  exact (Finset.card_filter_le ..).trans_eq (by simp [Nat.card_Icc])

end Erdos1189.Enumeration
