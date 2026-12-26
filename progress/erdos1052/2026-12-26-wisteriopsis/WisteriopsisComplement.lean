import WisteriopsisRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wlw_div (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (deep : l≤m) (le : i≤l) : pavC d l / 2^i=pavC d (l-i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,←Nat.div_div_eq_div_mul,ih (by omega)]
    obtain ⟨b,bb,eq⟩ := pav_child bad H (k:=l-(i+1)) (by omega)
    rw [show l-(i+1)+1=l-i by omega] at eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
    omega

theorem wlw_complement (pos : 0<M) (dv : M∣C+(r+1)) :
    C%M=M-1-r%M := by
  have lt := Nat.mod_lt r pos
  have step := (Nat.mod_modEq r M).add_right 1
  have eq : C+(r%M+1) ≡ (M-1-r%M)+(r%M+1) [MOD M] := by
    rw [show (M-1-r%M)+(r%M+1)=M by omega]
    exact (step.add_left C).trans (dv.modEq_zero_nat.trans (dvd_refl M).zero_modEq_nat)
  have endeq := Nat.ModEq.add_right_cancel' _ eq
  unfold Nat.ModEq at endeq
  rwa [Nat.mod_eq_of_lt (by omega : M-1-r%M<M)] at endeq

theorem wlw_high (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tr : t%4=2) (mt : t≤m) (sum : pavC d (t-1)+(r+1)=2^(t-1))
    (le : i+2≤t-1) :
    vscDigit (25-r%15) (2^i) (2^i-1-r%2^i)=true := by
  have cy := nerine_cycle (t-1)
  rw [show (t-1)%4=1 by omega,pow_one] at cy
  have res : pavC d (t-1)%15=(25-r%15+6)%15 := by omega
  have dg := pav_digit bad H (k:=t-1-i) (by omega) (by omega)
  rw [←wlw_div bad H (l:=t-1) (by omega) (by omega : i≤t-1)] at dg
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at dg
  have dn : 2^i∣pavC d (t-1)+(r+1) := by
    rw [sum]
    exact pow_dvd_pow 2 (by omega)
  rw [←wlw_complement (by positivity) dn]
  exact vsc_digit res (by tauto)

#print axioms wlw_div
#print axioms wlw_complement
#print axioms wlw_high

end FiveSeedForest
