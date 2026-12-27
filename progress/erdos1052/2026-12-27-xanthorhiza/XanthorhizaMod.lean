import WahlenbergiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def xrhLeft (s i k q : ℕ) :=
  if s=0 then 2^((i+k)/2+1)+2^i*q else 2^i*q

def xrhRight (s i k u : ℕ) :=
  if s=0 then 2^i*(1+2^u)+2^k else 2^i*(1+2^u)+2^k+2^((i+k)/2+1)

theorem xrh_phase (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p*r)
    (per : L=p-1 ∨ ∃ D, WhgPeriod p D L) (m : ℕ) :
    e%2=1 ∧ ∃ N : ℕ, e+m*L=2*N+r ∧ (2^N ≡ 1 [MOD p] ∨ 2^N+1 ≡ 0 [MOD p]) := by
  have odd : Odd e := by
    obtain ⟨n,S,H,_,rfl,_⟩ := bad
    have := H.residue
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨Nat.odd_iff.mp odd,?_⟩
  rcases per with rfl|⟨D,per⟩
  · have op := (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).1
    have := Nat.odd_iff.mp op
    refine ⟨_,?_,uro_shift_power pp op (r+m)⟩
    rw [fac,show p-1=2*(p/2) by omega]
    calc
      p*r+m*(2*(p/2)) = (2*(p/2)+1)*r+m*(2*(p/2)) := by
        exact congrArg (fun z => z*r+m*(2*(p/2))) (show p=2*(p/2)+1 by omega)
      _ = _ := by ring
  obtain ⟨N,span,period⟩ := whg_span fac per m
  exact ⟨N,span,whg_power pp period⟩

theorem xrh_mod (H : KalmiaSide e d j h u q (2^u)) (odd : Odd e)
    (ou : u%2=1) (dm : d ≡ 1 [MOD M]) (er : e+u+i=2*N+k)
    (phase : 2^N ≡ 1 [MOD M] ∨ 2^N+1 ≡ 0 [MOD M]) :
    ∃ s : ℕ, s<2 ∧ xrhLeft s i k q ≡ xrhRight s i k u [MOD M] := by
  have oe := Nat.odd_iff.mp odd
  have hit := (kalmia_partner H odd dm).mul_left (2^i)
  rw [mul_add,mul_add,←mul_assoc,←pow_add,←pow_add,
    show i+e/2+(u+3)/2=N+((i+k)/2+1) by omega,pow_add 2 N,
    ←mul_assoc (2^i) (2^e) (2^u),←pow_add 2 i e,←pow_add 2 (i+e) u,
    show i+e+u=N*2+k by omega,pow_add 2 (N*2),pow_mul] at hit
  rcases phase with pos|neg
  · have base := (pos.mul_right (2^((i+k)/2+1))).add_right (2^i*q)
    have top := ((pos.pow 2).mul_right (2^k)).add_left (2^i*(1+2^u))
    rw [one_mul] at base
    rw [one_pow,one_mul] at top
    exact ⟨0,by decide,base.symm.trans (hit.trans top)⟩
  have sq : (2^N)^2 ≡ 1 [MOD M] := by
    have sig := (ZMod.natCast_eq_natCast_iff _ _ _).mpr neg
    push_cast at sig
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [eq_neg_of_add_eq_zero_left sig,neg_sq,one_pow]
  have top := (sq.mul_right (2^k)).add_left (2^i*(1+2^u))
  rw [one_mul] at top
  have left := (neg.mul_right (2^((i+k)/2+1))).add_right (2^i*q)
  rw [add_mul,one_mul,zero_mul,zero_add,add_right_comm] at left
  exact ⟨1,by decide,left.symm.trans ((hit.trans top).add_right _)⟩

theorem xrh_eight (hit : q ≡ 1+2^u [MOD 8]) (ek : k%2=0) (big : 2≤k) (s : ℕ) :
    xrhLeft s 0 k q ≡ xrhRight s 0 k u [MOD 8] := by
  have pair : 2^(k/2+1) ≡ 2^k [MOD 8] ∧ 2^k+2^(k/2+1) ≡ 0 [MOD 8] := by
    by_cases eq : k=2
    · subst k
      decide
    have a : 2^(k/2+1) ≡ 0 [MOD 8] :=
      Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (show 3≤k/2+1 by omega))
    have b : 2^k ≡ 0 [MOD 8] :=
      Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (show 3≤k by omega))
    exact ⟨a.trans b.symm,b.add a⟩
  simp only [xrhLeft,xrhRight,zero_add,pow_zero,one_mul]
  split
  · rw [add_comm _ q]
    exact hit.add pair.1
  rw [add_assoc (1+2^u)]
  simpa only [add_zero] using hit.add pair.2.symm

#print axioms xrh_phase
#print axioms xrh_mod
#print axioms xrh_eight

end FiveSeedForest
