import UrospermumAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k m n o p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_shift_mod (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (dm : d ≡ 1 [MOD M]) (er : e=2*n+r) :
    (2^n ≡ 1 [MOD M] → 2^(r/2+(u+3)/2)+q ≡ 1+2^u+2^r*C [MOD M]) ∧
    (2^n+1 ≡ 0 [MOD M] → q ≡ 1+2^u+2^r*C+2^(r/2+(u+3)/2) [MOD M]) := by
  have hit := kalmia_partner H odd dm
  rw [←pow_add,show e/2+(u+3)/2=n+(r/2+(u+3)/2) by omega,
    pow_add 2 n,er,show 2*n=n*2 by omega,pow_add 2 (n*2),pow_mul] at hit
  constructor
  · intro pos
    have base := (pos.mul_right (2^(r/2+(u+3)/2))).add_right q
    have top := (((pos.pow 2).mul_right (2^r)).mul_right C).add_left (1+2^u)
    rw [one_mul] at base
    rw [one_pow,one_mul] at top
    exact base.symm.trans (hit.trans top)
  intro neg
  have sq : (2^n)^2 ≡ 1 [MOD M] := by
    have sig := (ZMod.natCast_eq_natCast_iff _ _ _).mpr neg
    push_cast at sig
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [eq_neg_of_add_eq_zero_left sig,neg_sq,one_pow]
  have top := ((sq.mul_right (2^r)).mul_right C).add_left (1+2^u)
  rw [one_mul] at top
  have left := (neg.mul_right (2^(r/2+(u+3)/2))).add_right q
  rw [add_mul,one_mul,zero_mul,zero_add,add_right_comm] at left
  exact left.symm.trans ((hit.trans top).add_right _)

theorem uro_shift_conflict (prime : M.Prime) (ne : ¬M∣2) (k : ℕ)
    (hit : 2^k+x ≡ y [MOD M]) (opp : x ≡ y+2^k [MOD M]) : False := by
  have prod := (opp.add_left (2^k)).symm.trans hit
  rw [add_comm y,←add_assoc,←two_mul,←pow_succ'] at prod
  have z : 2^(k+1) ≡ 0 [MOD M] := Nat.ModEq.add_right_cancel' y (by simpa using prod)
  exact ne (prime.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp z))

theorem uro_shift_match (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (dm : d ≡ 1 [MOD 15]) (er : e=2*n+r) :
    (2^(r/2+(u+3)/2)+q=1+2^u+2^r*C → n%4=0) ∧
    (q=1+2^u+2^r*C+2^(r/2+(u+3)/2) → n%2=1) := by
  obtain ⟨pos,neg⟩ := uro_shift_mod H odd (dm.of_dvd (show 3∣15 by decide)) er
  constructor
  · intro eq
    have even : n%2=0 := by
      by_contra ne
      have sig := istPrior_jade_three (e:=2*n+1) (by omega)
      rw [show (2*n+1)/2=n by omega] at sig
      exact uroPrior_kalmia_three _ (by rw [eq]) (neg sig)
    by_contra ne
    have sig : 2^n+1 ≡ 0 [MOD 5] := by
      apply ((uroPrior_lantana_mod n).add_right 1).trans
      rw [show n%4=2 by omega]
      decide
    have opp := (uro_shift_mod H odd (dm.of_dvd (show 5∣15 by decide)) er).2 sig
    exact uro_shift_conflict (by decide : Nat.Prime 5) (by decide) _ (by rw [eq]) opp
  intro eq
  by_contra ne
  have sig : 2^n ≡ 1 [MOD 3] := by
    rw [show n=2*(n/2) by omega,pow_mul]
    simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow (n/2)
  exact uroPrior_kalmia_three _ (pos sig) (by rw [eq])

#print axioms uro_shift_mod
#print axioms uro_shift_conflict
#print axioms uro_shift_match

end FiveSeedForest
