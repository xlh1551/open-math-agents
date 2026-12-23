import KolkwitziaRuns

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

def KolInv (W r : ℕ) : Prop := ∀ k : ℕ, 2*2^k≤r → 2^(2^k)+1∣W

theorem kol_cycle (div : 2*D∣n) : 2^n ≡ 1 [MOD 2^D+1] := by
  have cyc : 2^(2*D) ≡ 1 [MOD 2^D+1] := by
    rw [two_mul,pow_add]
    exact ile_square _
  simpa only [pow_zero] using wei_reduce cyc (Nat.mod_eq_zero_of_dvd div).symm

theorem kol_avoid (H : JncRun e d W r c z) (fit : D+2≤bayHeight d)
    (dp : 0<D) (ip : i≤z) : ¬2^D+1∣2^i*(2^c*W+(2^c-1))+1 := by
  have pos : 0<(2:ℕ)^D := by positivity
  obtain ⟨p,pr,factor⟩ := Nat.exists_prime_and_dvd (by omega : 2^D+1≠1)
  have bd := Nat.le_of_dvd (by omega : 0<2^D+1) factor
  have even : 2∣(2:ℕ)^D := dvd_pow_self 2 dp.ne'
  have oddp : p≠2 := by intro he;subst p;omega
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) fit
  rw [pow_add] at big
  have small : p<2^bayHeight d-1 := by omega
  obtain ⟨j,out⟩ := H.post
  have avoid := saffron_tail H.bad pr oddp small j (z-i)
  rw [out,show (2:ℕ)^z=2^(z-i)*2^i by rw [←pow_add,Nat.sub_add_cancel ip],
    mul_assoc,Nat.mul_div_cancel_left _ (by positivity : 0<(2:ℕ)^(z-i))] at avoid
  exact fun dv => avoid (factor.trans dv)

theorem kol_round (div : 2^D+1∣W) :
    2^c*W+(2^c-1)+1 ≡ 2^c [MOD 2^D+1] := by
  have pos : 0<(2:ℕ)^c := by positivity
  rw [add_assoc,Nat.sub_add_cancel pos]
  simpa only [zero_add] using ((dvd_mul_of_dvd_right div (2^c)).modEq_zero_nat.add_right (2^c))

theorem kol_double (H : JncRun e d W r c z) (fit : D+2≤bayHeight d)
    (dp : 0<D) (le : 2*D≤z) (div : 2^D+1∣W) (prev : D∣c) : 2*D∣c := by
  rcases ile_parity prev with ⟨dvd,_⟩|bad
  · exact dvd
  have eq := ((kol_round (c:=c) div).trans bad).add_right 1
  rw [add_assoc] at eq
  have hit := (eq.trans (dvd_refl (2^D+1)).modEq_zero_nat).mul_left (2^(2*D-1))
  rw [mul_zero,mul_add,show 2^(2*D-1)*(1+1:ℕ)=2^(2*D) by
    rw [show (1+1:ℕ)=2 by rfl,←pow_succ,Nat.sub_add_cancel (by omega : 1≤2*D)]] at hit
  have cyc := kol_cycle (D:=D) (dvd_refl (2*D))
  exact (kol_avoid H fit dp (by omega : 2*D-1≤z)
    (Nat.modEq_zero_iff_dvd.mp (((cyc.symm.add_left _).trans hit)))).elim

theorem kol_power (H : JncRun e d W r c z) (fit : r+2≤bayHeight d)
    (inv : KolInv W r) (left : 2^k≤r) (right : 2^k≤z) : 2^k∣c := by
  induction k with
  | zero => rw [pow_zero];exact one_dvd _
  | succ k ih =>
    rw [pow_succ'] at left right ⊢
    exact kol_double H (by omega : 2^k+2≤bayHeight d) (by positivity)
      right (inv k left) (ih (by omega) (by omega))

theorem kol_inherit (H : JncRun e d W r c z) (fit : r+2≤bayHeight d)
    (inv : KolInv W r) (short : z≤r) : KolInv (2^c*W+(2^c-1)) z := by
  intro k le
  have div := kol_power (k:=k+1) H fit inv (by rw [pow_succ'];omega) (by rw [pow_succ'];exact le)
  rw [pow_succ'] at div
  have eq := (kol_round (c:=c) (inv k (le.trans short))).trans (kol_cycle div)
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 (by rw [zero_add];exact eq))

#print axioms kol_cycle
#print axioms kol_avoid
#print axioms kol_round
#print axioms kol_double
#print axioms kol_power
#print axioms kol_inherit

end FiveSeedForest
