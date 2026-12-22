import YuccaLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure YuccaInput (u w d q : ℕ) : Prop where
  wl : 3≤w
  wu : w≤u
  odd : d%8=1
  oq : Odd q
  legal : Ivy (d-1)
  cap : q<2^w
  lo : 4*2^u<q^2
  main : 2^u*d^2+1 ≡ d*q [MOD 2^u*2^u]

theorem yucca_trial (H : YuccaInput u w d q) (eq : d ≡ a [MOD 2^w])
    (ok : yuccaTrial u w a=true) : False := by
  have inv := (yucca_low H.main).of_dvd (pow_dvd_pow 2 H.wu)
  have od := H.odd
  have h := H.lo
  simp only [yuccaTrial,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  obtain ⟨ck,rest⟩ := ok
  have exactQ := yucca_inverse H.wl (Nat.odd_iff.mpr (by omega)) H.cap eq inv ck
  rw [exactQ] at rest
  obtain ⟨⟨prod,xodd⟩,bad⟩ := rest.resolve_left h.not_ge
  let x := yuccaD (2^u) q a
  have xx : x%2=1 := xodd
  have other : 2^u*x^2+1 ≡ x*q [MOD 2^u*2^u] := prod.symm
  have same := yucca_lift H.oq H.main other
  have top : x<2^u*2^u := Nat.mod_lt _ (by positivity)
  have bits := yucca_legal H.legal (by omega) (show 0<x by omega) top same
  exact Bool.false_ne_true (bad.symm.trans bits)

#print axioms yucca_trial

end FiveSeedForest
