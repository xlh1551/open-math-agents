import KigeliaExamples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def lmnTiny (R : ℕ) : Finset ℕ :=
  if 45≤R then range (2^((R+13)/2)) else ∅

theorem lmn_tiny_size (R : ℕ) :
    (lmnTiny R).card=if 45≤R then 2^((R+13)/2) else 0 := by
  unfold lmnTiny
  split <;> simp

theorem lmn_tiny_sharp (R : ℕ) : 65536*(lmnTiny R).card≤2^R := by
  rw [lmn_tiny_size]
  split
  · change 2^16*2^((R+13)/2)≤2^R
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp

theorem lmn_tiny_card (R : ℕ) : 4096*(lmnTiny R).card≤2^R := by
  have := lmn_tiny_sharp R
  omega

theorem lmn_budget (fac : e=p^2) (base : 100≤Nat.log 2 e+u)
    (le : u≤R) (good : p%2^R∉lmnTiny R) : u+12≤Nat.log 2 e := by
  by_contra! small
  have big : 45≤R := by omega
  have low : p<2^((R+13)/2) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [←fac,←pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) e).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  apply good
  rw [lmnTiny,if_pos big]
  exact mem_range.mpr ((Nat.mod_le _ _).trans_lt low)

theorem lmn_lower_sign (dq : d*q ≡ 1 [MOD M]) (dd : D ≡ d [MOD M])
    (rp : r ≡ p [MOD M]) (V c : ℕ) :
    (M+3+15*p*c=V+q → 3*D+15*D*(r*c) ≡ V*D+1 [MOD M]) ∧
    (V+q+15*p*c=M+3 → V*D+1+15*D*(r*c) ≡ 3*D [MOD M]) := by
  have a : 3*D ≡ (M+3)*d [MOD M] := by
    have md : M+3 ≡ 3 [MOD M] := by
      simpa only [zero_add] using ((dvd_refl M).modEq_zero_nat.add_right 3)
    exact md.symm.mul dd
  have b : V*D+1 ≡ (V+q)*d [MOD M] := by
    rw [add_mul,mul_comm q d]
    exact (dd.mul_left V).add dq.symm
  have f : 15*D*(r*c) ≡ 15*p*c*d [MOD M] := by
    rw [show 15*p*c*d=15*d*(p*c) by ring]
    exact (dd.mul_left 15).mul (rp.mul_right c)
  constructor
  · intro eq
    apply (a.add f).trans
    rw [←add_mul,eq]
    exact b.symm
  intro eq
  apply (b.add f).trans
  rw [←add_mul,eq]
  exact a.symm

theorem lmn_lower (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (le : u≤R) (good : p%2^R∉lmnTiny R)
    (dd : D ≡ d [MOD 2^u]) (rp : r ≡ p [MOD 2^u]) :
    ∃ c : ℕ, 0<c ∧ (15*c)^2≤2^(u-12) ∧
      (3*D+15*D*(r*c) ≡ 2^((u+3)/2)*D+1 [MOD 2^u] ∨
       2^((u+3)/2)*D+1+15*D*(r*c) ≡ 3*D [MOD 2^u]) := by
  obtain ⟨_,_,_,lo,cap,base,_⟩ := jtr_facts bad pp fac H
  have large := (quill_facts bad).2.2.1
  have dq : d*q ≡ 1 [MOD 2^u] := by
    rw [←H.lower.first]
    simpa only [zero_mul,zero_add] using
      (((dvd_refl (2^u)).modEq_zero_nat.mul_right ((2^bayWidth d-d)^2)).add_right 1)
  rcases jtr_signed bad pp fac H with ⟨c,res,eq,step⟩|⟨c,res,eq,step⟩
  · refine ⟨c,by split at res <;> omega,?_,Or.inl ((lmn_lower_sign dq dd rp _ c).1 eq)⟩
    refine kgl_power (x:=m) fac (by omega) ?_ (by omega)
    rw [mul_assoc,mul_comm c,←mul_assoc]
    have := H.upper
    omega
  refine ⟨c,by split at res <;> omega,?_,Or.inr ((lmn_lower_sign dq dd rp _ c).2 eq)⟩
  have := lmn_budget fac base le good
  refine kgl_power (x:=u) fac (by omega) ?_ (by omega)
  rw [mul_assoc,mul_comm c,←mul_assoc]
  exact step

#print axioms lmn_tiny_size
#print axioms lmn_tiny_sharp
#print axioms lmn_tiny_card
#print axioms lmn_budget
#print axioms lmn_lower_sign
#print axioms lmn_lower

end FiveSeedForest
