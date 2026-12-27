import AnagallisBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

theorem ang_two {p : ℕ} (pp : p.Prime) : (angRoots p).card ≤ 2 := by
  let : Fact p.Prime := ⟨pp⟩
  let castRoot : ℕ → ZMod p := fun t => t
  have inject : Set.InjOn castRoot (angRoots p : Set ℕ) := by
    intro a ha b hb eq
    exact ((ZMod.natCast_eq_natCast_iff a b p).mp eq).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  rw [← card_image_of_injOn inject]
  apply aln_two
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
  have root := (ZMod.natCast_eq_natCast_iff (t^2+t+1) 0 p).mpr (mem_filter.mp ht).2
  simpa only [castRoot, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero] using root

theorem ang_event {E U V p : ℕ} (rep : AlcRep E U V) (pp : p.Prime) (dv : p ∣ E) :
    ∃ t ∈ angRoots p, U ≡ t*V [MOD p] := by
  let : Fact p.Prime := ⟨pp⟩
  let q : ZMod p := (U : ZMod p) / V
  let t := q.val
  have tc : (t : ZMod p) = q := ZMod.natCast_zmod_val q
  refine ⟨t, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt q), ?_⟩, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have root : q^2+q+1 = 0 := alc_root rep dv
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero, tc] using root
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, tc]
    exact (div_mul_cancel₀ _ (alc_vnz rep dv)).symm

#print axioms ang_two
#print axioms ang_event

end FiveSeedForest
