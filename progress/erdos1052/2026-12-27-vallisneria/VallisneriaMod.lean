import VallisneriaPositive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def vlsLeft (s t u q : ℕ) :=
  if s=0 then 2^t*q+2^(t/2+(u+3)/2) else 2^t*q

def vlsRight (s t u C : ℕ) :=
  if s=0 then 2^t*(1+2^u)+C else 2^t*(1+2^u)+C+2^(t/2+(u+3)/2)

theorem vls_split (op : Odd p) (fac : e=p*r) (shift : r+t=m*(p-1)) :
    e+t=2*(p/2*(r+m)) := by
  have odd := Nat.odd_iff.mp op
  have hp : p=2*(p/2)+1 := by omega
  calc
    e+t = p*r+t := by rw [fac]
    _ = (2*(p/2)+1)*r+t := congrArg (fun x => x*r+t) hp
    _ = 2*(p/2)*r+(r+t) := by ring
    _ = 2*(p/2*(r+m)) := by rw [shift,show p-1=2*(p/2) by omega];ring

theorem vls_mod (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (dm : d ≡ 1 [MOD M]) (er : e+t=2*n) :
    (2^n ≡ 1 [MOD M] → vlsLeft 0 t u q ≡ vlsRight 0 t u C [MOD M]) ∧
    (2^n+1 ≡ 0 [MOD M] → vlsLeft 1 t u q ≡ vlsRight 1 t u C [MOD M]) := by
  have oe := Nat.odd_iff.mp odd
  have hit := (kalmia_partner H odd dm).mul_left (2^t)
  rw [mul_add,mul_add,←mul_assoc,←pow_add,←pow_add,
    show t+e/2+(u+3)/2=n+(t/2+(u+3)/2) by omega,pow_add 2 n,
    ←mul_assoc (2^t) (2^e) C,←pow_add 2 t e,show t+e=n*2 by omega,pow_mul] at hit
  constructor
  · intro pos
    have base := (pos.mul_right (2^(t/2+(u+3)/2))).add_right (2^t*q)
    have top := ((pos.pow 2).mul_right C).add_left (2^t*(1+2^u))
    rw [one_mul] at base
    rw [one_pow,one_mul] at top
    have rel := base.symm.trans (hit.trans top)
    rw [add_comm _ (2^t*q)] at rel
    exact rel
  intro neg
  have sq : (2^n)^2 ≡ 1 [MOD M] := by
    have sig := (ZMod.natCast_eq_natCast_iff _ _ _).mpr neg
    push_cast at sig
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [eq_neg_of_add_eq_zero_left sig,neg_sq,one_pow]
  have top := (sq.mul_right C).add_left (2^t*(1+2^u))
  rw [one_mul] at top
  have left := (neg.mul_right (2^(t/2+(u+3)/2))).add_right (2^t*q)
  rw [add_mul,one_mul,zero_mul,zero_add,add_right_comm] at left
  exact left.symm.trans ((hit.trans top).add_right _)

theorem vls_sign (bad : PoppyBad e d)
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (pp : p.Prime) (fac : e=p*r) (shift : r+t=m*(p-1)) :
    t%2=1 ∧ ∃ s : ℕ, s<2 ∧ vlsLeft s t u q ≡ vlsRight s t u C [MOD p] := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have op := (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).1
  have er := vls_split op fac shift
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  have de := (jade_small_mod dv (kalmia_limit side).1).1
  have dp := de.of_dvd (show p∣padicValNat 2 n from ⟨r,fac⟩)
  obtain ⟨pos,neg⟩ := vls_mod side odd dp er
  refine ⟨by omega,?_⟩
  rcases uro_shift_power pp op (r+m) with sig|sig
  · exact ⟨0,by decide,pos sig⟩
  exact ⟨1,by decide,neg sig⟩

#print axioms vls_split
#print axioms vls_mod
#print axioms vls_sign

end FiveSeedForest
