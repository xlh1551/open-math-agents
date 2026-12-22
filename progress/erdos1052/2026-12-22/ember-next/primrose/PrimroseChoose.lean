import PrimroseState

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

theorem primrose_choose (big : 1<D) (dp : 0<d) (cop : D.Coprime ξ.natAbs)
    (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J]) (sz : ξ.natAbs<2^i) (ij : i≤J) :
    ∃ z : ℕ, Primrose D d J ξ i z := by
  let a := (d-1)%2^i+1
  let Y := (d-1)/2^i
  have le := Nat.mod_lt (d-1) (show 0<2^i by positivity)
  have dec : d=a+2^i*Y := by
    have := Nat.div_add_mod (d-1) (2^i)
    unfold a Y
    omega
  obtain ⟨v,hv⟩ := inv.dvd
  let x := -((D:ℤ)*Y+2^(J-i)*v)
  have eq : (2:ℤ)^i*x=(D:ℤ)*a-ξ := by
    rw [dec,show J=i+(J-i) by omega,pow_add] at hv
    push_cast at hv
    unfold x
    linear_combination hv
  obtain ⟨xp,xl⟩ := primrose_bounds (by unfold a;omega) (by unfold a;omega) sz eq
  let z := x.toNat
  have zx : (z:ℤ)=x := Int.toNat_of_nonneg xp
  rw [←zx] at eq
  have cz := primrose_coprime cop eq
  have ne : ¬D∣z := by
    intro dv
    have := Nat.le_of_dvd (by decide : 0<1)
      (show D∣1 by rw [←cz.gcd_eq_one];exact Nat.dvd_gcd (dvd_refl D) dv)
    omega
  have nz : z≠0 := fun h => ne (h.symm ▸ dvd_zero D)
  have nd : z≠D := fun h => ne (h.symm ▸ dvd_refl D)
  refine ⟨z,by omega,by omega,cz,?_,?_⟩
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-(a:ℤ),by rw [eq];ring⟩
  change D*Y+z ≡ 0 [MOD 2^(J-i)]
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [zx]
  exact Int.modEq_iff_dvd.mpr ⟨v,by unfold x;ring⟩

#print axioms primrose_choose

end FiveSeedForest
