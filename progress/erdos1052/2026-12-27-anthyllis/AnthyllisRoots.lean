import AngelicaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p : ℕ}

theorem aty_cube (pp : p.Prime) (split : p%3=1) :
    ∃ z : ZMod p, z^3=1 ∧ z≠1 := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨g,ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at ord
  let k := (p-1)/3
  have sz := pp.two_le
  have eq : k*3=orderOf g := by unfold k;omega
  have h : (g^k)^3=1 := by rw [←pow_mul,eq,pow_orderOf_eq_one]
  refine ⟨↑(g^k),by simpa using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h,?_⟩
  intro he
  have no : g^k=1 := Units.ext he
  have kp : 0<k := by omega
  have := orderOf_le_of_pow_eq_one kp no
  omega

theorem aty_roots (pp : p.Prime) (split : p%3=1) :
    (angRoots p).card=2 := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨z,hz,nz⟩ := aty_cube pp split
  have first : z^2+z+1=0 := by
    have h : (z-1)*(z^2+z+1)=0 := by linear_combination hz
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr nz)
  have second : (z^2)^2+z^2+1=0 := by linear_combination z*hz+first
  have diff : z≠z^2 := by
    intro same
    apply nz
    calc
      z = z^2 := same
      _ = z^3 := by linear_combination z*same
      _ = 1 := hz
  have mem (a : ZMod p) (ha : a^2+a+1=0) : a.val∈angRoots p := by
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt a),?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_zero,ZMod.natCast_zmod_val] using ha
  have ne : z.val≠(z^2).val := fun e => diff (ZMod.val_injective p e)
  apply le_antisymm (ang_two pp)
  have sub : ({z.val,(z^2).val} : Finset ℕ) ⊆ angRoots p :=
    insert_subset (mem _ first) (singleton_subset_iff.mpr (mem _ second))
  simpa [ne] using card_le_card sub

#print axioms aty_cube
#print axioms aty_roots

end FiveSeedForest
