import UrospermumShiftPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k m n o p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_shift_power (pp : p.Prime) (op : Odd p) (b : ℕ) :
    2^(p/2*b) ≡ 1 [MOD p] ∨ 2^(p/2*b)+1 ≡ 0 [MOD p] := by
  rw [pow_mul]
  rcases istPrior_jade_sign pp op with ⟨_,sig⟩|⟨_,sig⟩
  · exact Or.inl (by simpa only [one_pow] using sig.pow b)
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sig
  push_cast at eq
  rcases Nat.even_or_odd b with ev|ob
  · left
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [eq_neg_of_add_eq_zero_left eq,ev.neg_pow,one_pow]
  right
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [eq_neg_of_add_eq_zero_left eq,ob.neg_pow,one_pow,neg_add_cancel]

theorem uro_shift_split (op : Odd p) (fac : e=p*r) (shift : r=m*(p-1)+t) :
    e=2*(p/2*(r+m))+t := by
  have odd := Nat.odd_iff.mp op
  have hp : p=2*(p/2)+1 := by omega
  have hr : r=m*(2*(p/2))+t := by rw [←show p-1=2*(p/2) by omega];exact shift
  calc
    e = p*r := fac
    _ = (2*(p/2)+1)*r := congrArg (· * r) hp
    _ = 2*(p/2)*r+r := by ring
    _ = 2*(p/2)*r+(m*(2*(p/2))+t) := congrArg (2*(p/2)*r+·) hr
    _ = 2*(p/2*(r+m))+t := by ring

theorem uro_shift_sign (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (pp : p.Prime) (fac : e=p*r) (shift : r=m*(p-1)+t) (tt : 7≤t)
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
  have er := uro_shift_split op fac shift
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
  rcases uro_shift_power pp op (r+m) with sig|sig
  · exact ⟨0,by decide,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨xp,pos sig⟩,ne 0⟩
  exact ⟨1,by decide,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨yp,neg sig⟩,ne 1⟩

#print axioms uro_shift_power
#print axioms uro_shift_split
#print axioms uro_shift_sign

end FiveSeedForest
