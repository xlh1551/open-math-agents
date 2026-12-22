import TulipBlock

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_residue (T : Tamarisk d j u q w A n X v L Y) (S : TulipScale u g m p n v l a b c r)
    (size : A≤2^p) (large : 1<A) (dv : 2^l∣A-1)
    (db : d=A+2^(3*l)*B) (eq : d-1=2^l*y) (oy : Odd y) :
    ∃ z, A=1+2^l*z ∧ Odd z ∧ 15∣z ∧ z<2^a := by
  obtain ⟨z,hz⟩ := dv
  have lp := S.lp
  have val : A=1+2^l*z := by omega
  have odd : Odd z := by
    obtain ⟨k,hk⟩ := pow_dvd_pow 2 (show l+1≤3*l by omega)
    rw [pow_succ] at hk
    have same : 2^l*y=2^l*(z+2*k*B) := by
      rw [mul_add,show 2^l*(2*k*B)=2^l*2*k*B by ring,←hk]
      omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^l) same
    rw [mul_assoc 2] at this
    have := Nat.odd_iff.mp oy
    exact Nat.odd_iff.mpr (by omega)
  have f : 15∣z := by
    have cop := (show Nat.Coprime 15 2 by decide).pow_right l
    apply cop.dvd_of_dvd_mul_left
    have := T.phase
    omega
  have m1 := S.ps
  rw [m1,pow_add] at size
  exact ⟨z,val,odd,f,lt_of_mul_lt_mul_left (by omega : 2^l*z<2^l*2^a) (Nat.zero_le _)⟩

#print axioms tulip_residue

end FiveSeedForest
