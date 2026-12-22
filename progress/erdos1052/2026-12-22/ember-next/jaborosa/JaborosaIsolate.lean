import JaborosaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jb_isolate (legal : Ivy z) (md : z ≡ x [MOD 2^n])
    (small : 2*x<2^n) : x%15=0 := by
  cases n with
  | zero => rw [pow_zero] at small;omega
  | succ i =>
    rw [pow_succ] at small md
    let v := z/(2^i*2)
    have eq : z=x+2^i*(2*v) := by
      have rem : z%(2^i*2)=x := Eq.trans md (Nat.mod_eq_of_lt (by omega))
      have := Nat.mod_add_div z (2^i*2)
      rw [rem,mul_assoc] at this
      exact this.symm
    have cut : z/2^i=2*v := by
      rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
    have top : 15∣2*v := Nat.dvd_of_mod_eq_zero (waterlily_even legal cut (by omega))
    have all := nerine_fifteen legal
    have div := dvd_mul_of_dvd_right top (2^i)
    omega

theorem jb_residue (S : IrisTerminal u q m a b T) (pos : 1≤m) (oq : Odd q)
    (inv : q*d ≡ 1 [MOD 2^u]) (time : l=min (m+1) (u-2*m)) :
    d ≡ T*a^2 [MOD 2^l] := by
  have base : q*(T*a^2)+2*2^m*T ≡ 1 [MOD 2^l] := by
    rw [iris_expansion S]
    exact Nat.add_modEq_left_iff.mpr (dvd_add
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : l≤2*m)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : l≤u-2*m)) _))
  have hit : q*(T*a^2) ≡ 1 [MOD 2^l] := by
    apply Nat.ModEq.trans _ base
    apply Nat.ModEq.symm
    rw [←pow_succ' 2 m]
    exact Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : l≤m+1)) _)
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr oq).pow_right l).symm
    ((inv.of_dvd (pow_dvd_pow 2 (by omega : l≤u))).trans hit.symm)

#print axioms jb_isolate
#print axioms jb_residue

end FiveSeedForest
