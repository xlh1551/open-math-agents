import HyssopWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hyssop_sub (eq : q+z ≡ 3 [MOD M]) (bound : z<M) :
    (M+3-q%M)%M=z := by
  have lt := Nat.mod_lt q (by omega : 0<M)
  have hit : M+3-q%M ≡ z [MOD M] := by
    apply Nat.ModEq.add_right_cancel' (q%M)
    rw [Nat.sub_add_cancel (by omega)]
    unfold Nat.ModEq
    rw [Nat.add_mod_mod,add_comm z]
    exact (Nat.add_modEq_right_iff.mpr (dvd_refl M)).trans eq.symm
  exact Eq.trans hit (Nat.mod_eq_of_lt bound)

theorem hyssop_legal (legal : Ivy (d-1)) (dp : 0<d) (xp : 0<x) (bound : x<2^w)
    (same : d ≡ x [MOD 2^w]) : yuccaBits w (x-1)=true := by
  have pred : d-1 ≡ x-1 [MOD 2^w] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel dp,Nat.sub_add_cancel xp]
  have hit := ivy_base legal w
  unfold Nat.ModEq at pred
  rw [pred] at hit
  have bits := yucca_bits hit
  rwa [Nat.mod_eq_of_lt (show x-1<2^w by omega)] at bits

theorem hyssop_impossible (legal : Ivy (d-1)) (dp : 0<d) (lo : 3≤w)
    (inv : d*q ≡ 1 [MOD 2^w]) (oq : Odd q)
    (mul : yuccaQ (2^w) q*q%2^w=1) (odd : yuccaQ (2^w) q%2=1)
    (no : yuccaBits w (yuccaQ (2^w) q-1)=false) : False := by
  have step : yuccaQ (2^w) q*q ≡ 1 [MOD 2^w] := by
    unfold Nat.ModEq
    rw [mul,Nat.mod_eq_of_lt (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : w≠0))]
  have eq := Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_right.mpr oq).pow_right w).symm (inv.trans step.symm)
  have ok := hyssop_legal legal dp (by omega : 0<yuccaQ (2^w) q)
    (Nat.mod_lt _ (by positivity)) eq
  simp [ok] at no

#print axioms hyssop_sub
#print axioms hyssop_legal
#print axioms hyssop_impossible

end FiveSeedForest
