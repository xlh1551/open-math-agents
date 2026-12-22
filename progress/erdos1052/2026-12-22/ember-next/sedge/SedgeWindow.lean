import SedgeApply

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_alternative (eq : α ≡ β [ZMOD (U:ℤ)^k]) (small : β.natAbs≤D) :
    α.natAbs≤D ∨ U^k≤α.natAbs+D := by
  by_cases same : β=α
  · exact Or.inl (same ▸ small)
  right
  obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp eq
  have dv : U^k∣(β-α).natAbs :=
    ⟨l.natAbs,by rw [hl,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]⟩
  have nz : 0<(β-α).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr same)
  have triangle : (β-α).natAbs≤β.natAbs+α.natAbs := by
    simpa only [sub_eq_add_neg,Int.natAbs_neg] using Int.natAbs_add_le β (-α)
  have := Nat.le_of_dvd nz dv
  omega

theorem sedge_window (box : SedgeBox U R N k α h) (hb : b≤1) :
    let D := h*(N^(k-1)*R*U^(k-1))
    let V := α*(R:ℤ)^b
    V.natAbs≤D ∨ U^k≤V.natAbs+D := by
  obtain ⟨z,eq,sz⟩ := box 0 b hb
  rw [pow_zero,mul_one] at eq
  rw [pow_zero,one_mul] at sz
  exact sedge_alternative eq sz

#print axioms sedge_alternative
#print axioms sedge_window

end FiveSeedForest
