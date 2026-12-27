import WahlenbergiaPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem whg_positive_sign (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (pp : p.Prime) (fac : e=p*r) (er : e=2*N+t)
    (period : 2^(2*N) ≡ 1 [MOD p]) (tt : 7≤t)
    (ke : 64*K≤e) (cap : 2^t<2*(p*2^K)) :
    t%2=1 ∧ ∃ s : ℕ, s<2 ∧ uroLeft s t u q ≡ uroRight s t u C [MOD 8*p] ∧
      uroLeft s t u q≠uroRight s t u C := by
  obtain ⟨_,_,large,width,_,near⟩ := quill_facts bad
  rw [←dist] at width
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold elmDistance at dist;omega
  have op := (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).1
  have pe : p≤padicValNat 2 n := Nat.le_of_dvd (by omega) ⟨r,fac⟩
  have ht := fern_candidate D free
  obtain ⟨_,path,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  obtain ⟨de,df,eight⟩ := jade_small_mod dv (kalmia_limit side).1
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  obtain ⟨span,room,deep,lim⟩ :=
    uro_room large width dist ht fail pe ke cap (oncPrior_kalmia_small side fail (by omega))
  have ne := uro_shift_exclude side er odd ou oh (wattle_ivy path) eight df near
    span room deep lim tt ht
  have dp := de.of_dvd (show p∣padicValNat 2 n from ⟨r,fac⟩)
  obtain ⟨pos,neg⟩ := uro_shift_mod side odd dp er
  obtain ⟨xp,yp⟩ := uroPrior_kalmia_mod8 (C:=C) tt (kalmia_eight side odd (by omega) eight)
  have cop : Nat.Coprime 8 p := (Nat.coprime_two_left.mpr op).pow_left 3
  refine ⟨by omega,?_⟩
  rcases whg_power pp period with sig|sig
  · exact ⟨0,by decide,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨xp,pos sig⟩,ne 0⟩
  exact ⟨1,by decide,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨yp,neg sig⟩,ne 1⟩

theorem whg_negative_sign (bad : PoppyBad e d)
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (pp : p.Prime) (fac : e=p*r) (er : e+t=2*N)
    (period : 2^(2*N) ≡ 1 [MOD p]) :
    t%2=1 ∧ ∃ s : ℕ, s<2 ∧ vlsLeft s t u q ≡ vlsRight s t u C [MOD p] := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  have de := (jade_small_mod dv (kalmia_limit side).1).1
  have dp := de.of_dvd (show p∣padicValNat 2 n from ⟨r,fac⟩)
  obtain ⟨pos,neg⟩ := vls_mod side odd dp er
  refine ⟨by omega,?_⟩
  rcases whg_power pp period with sig|sig
  · exact ⟨0,by decide,pos sig⟩
  exact ⟨1,by decide,neg sig⟩

#print axioms whg_positive_sign
#print axioms whg_negative_sign

end FiveSeedForest
