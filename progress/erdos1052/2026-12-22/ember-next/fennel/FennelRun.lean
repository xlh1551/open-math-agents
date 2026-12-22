import FennelQuotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_run (H : NettleUpper e d f x j h q) (ivy : Ivy (d-1))
    (odd : Odd d) (large : 37≤e) (room : 37≤x+1) (wide : 325≤j)
    (Yeq : Y=(d-1)/2^u) (hit : Y+f=2^(x+1)+N) (rem : Y%15=r)
    (ux : u=j-x) (wx : w≤u) (wp : 3≤w) (wc : w≤34)
    (quot : n=(q-1)/2^w) (ok : fennelRun u w n N r l a (2^i)=true)
    (low : 3≤ i) (high : i≤w+3) (len : l=w-i)
    (legal : Ivy z) (eq : d=a+2^i*z) : False := by
  induction l using Nat.strong_induction_on generalizing a i z with
  | h l ih =>
    have mod : d ≡ a [MOD 2^i] := by
      rw [eq,add_comm]
      exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
    have cut := fennel_cut H ivy odd large room Yeq hit rem rfl low (by omega) mod
    cases l with
    | zero =>
      rw [fennelRun,cut,Bool.false_or] at ok
      have value := fennel_quotient H (by omega : w≤j-x) (by omega) quot
        (mod.of_dvd (pow_dvd_pow 2 (by omega)))
      rw [←value] at ok
      have main : 1*d^2+2^u ≡ d*q [MOD 2^j] := by rw [one_mul,ux];exact H.main
      exact dill_tail main ok (by rw [←pow_add];exact pow_dvd_pow 2 (by omega)) legal eq
    | succ l =>
      rw [fennelRun,cut,Bool.false_or,Bool.and_eq_true] at ok
      have e1 : 2*2^i=2^(i+1) := (pow_succ' 2 i).symm
      have e4 : 16*2^i=2^(i+4) := by rw [add_comm i,pow_add];rfl
      rw [e1,e4] at ok
      rcases yucca_split legal with ⟨y,rfl,hy⟩|⟨y,rfl,hy⟩
      · exact ih l (by omega) ok.1 (by omega) (by omega) (by omega) hy
          (by rw [eq,←e1];ring)
      exact ih (l-3) (by omega) ok.2 (by omega) (by omega) (by omega) hy
        (by rw [eq,←e4];ring)

#print axioms fennel_run

end FiveSeedForest
