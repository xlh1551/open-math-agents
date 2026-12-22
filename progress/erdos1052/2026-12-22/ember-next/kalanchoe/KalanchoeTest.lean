import KalanchoeStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ka_recover (eq : 1+a*b=2^m*T)
    (aa : a ≡ x [MOD 15]) (bb : b ≡ y [MOD 15]) :
    T ≡ kaT x y (m%4) [MOD 15] := by
  have step := ((ka_unit m).mul_right T).symm
  rw [one_mul,mul_right_comm,←eq] at step
  apply step.trans
  apply (((aa.mul bb).add_left 1).mul_right _).trans
  exact (Nat.mod_modEq _ _).symm

theorem ka_test (eq : 1+a*b=2^m*T) (aa : a ≡ x [MOD 15]) (bb : b ≡ y [MOD 15])
    (pass : (T*a^2)%15=1) : (kaT x y (m%4)*x^2)%15=1 := by
  have h := (ka_recover eq aa bb).mul (aa.pow 2)
  exact Eq.trans (show (kaT x y (m%4)*x^2)%15=(T*a^2)%15 from h.symm) pass

theorem ka_left (ou : Odd u) (form : j=n*u+w)
    (S : IrisTerminal u q w a b T)
    (aa : a ≡ kaX (j%4) (u%4) (n%24) [MOD 15])
    (bb : b ≡ kaZ (j%4) (u%4) (n%24) (w%4) [MOD 15])
    (pass : (T*a^2)%15=1) : False := by
  have test := ka_test S.link aa bb pass
  rw [ka_w form] at test
  have row := ka_row _ (Nat.mod_lt j (by decide)) _ (Nat.mod_lt u (by decide))
    (by have := Nat.odd_iff.mp ou;omega) _ (Nat.mod_lt n (by decide))
  exact row.1 test

theorem ka_right (ou : Odd u) (form : j=n*u+w) (wu : w<u)
    (S : IrisTerminal u q (u-w) a b T)
    (aa : a ≡ kaZ (j%4) (u%4) (n%24) (w%4) [MOD 15])
    (bb : b ≡ kaX (j%4) (u%4) (n%24) [MOD 15])
    (pass : (T*a^2)%15=1) :
    j%4=3 ∧ n%6=5 ∧ (((u-w)%4=3 ∧ T%15=4) ∨ ((u-w)%4=1 ∧ T%15=1)) := by
  have test := ka_test S.link aa bb pass
  have recov := ka_recover S.link aa bb
  have eq : (u-w)%4=(u%4+4-w%4)%4 := by omega
  rw [eq,ka_w form] at test recov
  have row := ka_row _ (Nat.mod_lt j (by decide)) _ (Nat.mod_lt u (by decide))
    (by have := Nat.odd_iff.mp ou;omega) _ (Nat.mod_lt n (by decide))
  obtain ⟨jm,nm,alt⟩ := row.2 test
  rw [eq,ka_w form]
  unfold Nat.ModEq at recov
  omega

#print axioms ka_recover
#print axioms ka_test
#print axioms ka_left
#print axioms ka_right

end FiveSeedForest
