import FreeQuinaryMutualExclusions
namespace FourEightSupplier

theorem no_square_883 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4) :
    ¬883^2∣n.factorization 5/4 := by
  intro dv
  have first := (by decide : 883∣883^2).trans dv
  have q := seed_from_index four first (show 21193∣1+5^(4*883) from divisor_of_power (fuel:=12) (by decide) (by decide) (by decide +kernel))
  have r := seed_from_index four dv (show 18712537∣1+5^(4*883^2) from divisor_of_power (fuel:=22) (by decide) (by decide) (by decide +kernel))
  have C := freeRules h hs four
  have pp := C.root (by norm_num : Nat.Prime 21193) (by decide) (by decide) q
  have a := C.child pp (by norm_num : Nat.Prime 10597) (by decide) (by decide) (by decide)
  have rp := C.root (by norm_num : Nat.Prime 18712537) (by decide) (by decide) r
  have b := C.child rp (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide)
  exact (by decide : 10597≠13) (C.unique a b (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide))

end FourEightSupplier
