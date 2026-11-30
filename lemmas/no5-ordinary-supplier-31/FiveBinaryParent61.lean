import FiveDoublePrimeOwnedPair

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset

private theorem order_neg_two_mod_61 : orderOf (-2 : ZMod 61)=60 := by
  refine (orderOf_eq_iff (by decide : 0<(60:ℕ))).mpr ⟨by decide +kernel,?_⟩
  intro j hj
  exact (show ∀i : Fin 60, 0 < i.val → (-2 : ZMod 61)^i.val≠1 by decide +kernel)
    ⟨j,hj⟩

/-- The prime 61 cannot come directly from the factor attached to a power of
two with odd exponent. A component containing 31 therefore contains a further
ordinary supplier whose successor is a multiple of 61. -/
theorem binary_owns_31_has_parent_of_61 {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (dp : 0<d) (has31 : 31∈blockForest n S d) :
    ∃r∈blockForest n S d, 61∣r+1 := by
  have has61 := (binary_owns_31_pair D big h13 ids dp has31).1
  have noRoot : ¬61∣block d := by
    intro h
    have residue:=D.residue
    have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    have seedDiv:=h.trans ((block_dvd dp).trans (binary_lift D ids))
    have c:=index_order odd seedDiv
    rw [order_neg_two_mod_61] at c
    have mod2:=Nat.odd_iff.mp odd
    omega
  obtain ⟨r,rm,link⟩ := (seed_or_parent has61).resolve_left noRoot
  exact ⟨r,rm,link.2.2⟩

end FiveSeedForest

#print axioms FiveSeedForest.binary_owns_31_has_parent_of_61
