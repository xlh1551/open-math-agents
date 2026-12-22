import NasturtiumRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nast_digit (np : 0<n) (legal : Ivy x) (small : A*D<2^n) (odd : Odd (A*Y))
    (dv : (2^n)^(i+2)∣x+1+A*(D+2^n*Y)) :
    x%2^n+1+A*D=2^n ∧ Ivy (x/2^n) ∧ (2^n)^(i+1)∣x/2^n+1+A*Y ∧
      1+A*D ≡ 2^n [MOD 15] := by
  obtain ⟨eq,tail⟩ := nast_split (i:=i+1) small dv
  have two := (dvd_pow_self 2 np.ne').trans ((dvd_pow_self _ (Nat.succ_ne_zero i)).trans tail)
  have ev := Nat.odd_iff.mp odd
  have next := ixora_zero legal (show x/2^n%2=0 by omega)
  refine ⟨eq,next,tail,?_⟩
  have mul : 2^n*(x/2^n) ≡ 0 [MOD 15] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (Nat.dvd_of_mod_eq_zero (nerine_fifteen next)) _)
  have zero := (Nat.ModEq.refl (x%2^n)).add mul
  rw [Nat.mod_add_div,add_zero] at zero
  have clean := nerine_fifteen legal
  unfold Nat.ModEq at zero ⊢
  omega

theorem nast_odd (hp : 0<n) (a : Odd A) (b : Odd D) : Odd (A*(D+2^n*Y)) := by
  have ev := dvd_mul_of_dvd_left (dvd_pow_self 2 hp.ne') Y
  exact a.mul (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp b;omega))

#print axioms nast_digit
#print axioms nast_odd

end FiveSeedForest
