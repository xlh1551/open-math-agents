import JasmineRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jasmine_seven {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (res : padicValNat 2 n%80=23) :
    let e := padicValNat 2 n
    4*bayHeight d+Nat.log 2 e≤e+15 ∨
      2^51≤e ∧ (e%11=2 → 2^67≤e ∧ (e%13=12 → 2^99≤e)) := by
  intro e
  by_cases ok : 4*bayHeight d+Nat.log 2 e≤e+15
  · exact Or.inl ok
  have large : 524288≤e := cassia_failure D free (Nat.lt_of_not_ge ok)
  change e%80=23 at res
  have g0 : jasmineGap e 0=7 := by
    rw [jasmineGap,jasmineFirst]
    norm_num [show e%16=7 by omega]
  have g1 : jasmineGap e 1=39 := by rw [jasmineGap,g0];rfl
  have g2 : jasmineGap e 2=55 := by rw [jasmineGap,g1];rfl
  have g3 : jasmineGap e 3=87 := by rw [jasmineGap,g2];rfl
  have h0 : ¬JasminePossible e (jasmineGap e 0) := by
    rw [g0]
    exact jasmine_reject_height (p:=5) (by omega) (by decide) (by omega)
  have b1 : 2^(jasmineGap e 1+12)≤e :=
    ((jasmine_sieve D free 1 (by intro i hi;interval_cases i;exact h0)).resolve_left ok).2
  rw [g1] at b1
  refine Or.inr ⟨b1,?_⟩
  intro v
  have h1 : ¬JasminePossible e (jasmineGap e 1) := by
    rw [g1]
    exact jasmine_reject_height (p:=11) (by omega) (by decide) (by omega)
  have b2 : 2^(jasmineGap e 2+12)≤e :=
    ((jasmine_sieve D free 2 (by intro i hi;interval_cases i <;> assumption)).resolve_left ok).2
  rw [g2] at b2
  refine ⟨b2,?_⟩
  intro w
  have h2 : ¬JasminePossible e (jasmineGap e 2) := by
    rw [g2]
    exact jasmine_reject_height (p:=13) (by omega) (by decide) (by omega)
  have b3 : 2^(jasmineGap e 3+12)≤e :=
    ((jasmine_sieve D free 3 (by intro i hi;interval_cases i <;> assumption)).resolve_left ok).2
  rw [g3] at b3
  exact b3

theorem jasmine_one {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (res : padicValNat 2 n%80=49) :
    let e := padicValNat 2 n
    4*bayHeight d+Nat.log 2 e≤e+15 ∨
      2^61≤e ∧ (e%7=3 → 2^93≤e) := by
  intro e
  by_cases ok : 4*bayHeight d+Nat.log 2 e≤e+15
  · exact Or.inl ok
  have large : 524288≤e := cassia_failure D free (Nat.lt_of_not_ge ok)
  change e%80=49 at res
  have g0 : jasmineGap e 0=33 := by
    rw [jasmineGap,jasmineFirst]
    norm_num [show e%16=1 by omega]
  have g1 : jasmineGap e 1=49 := by rw [jasmineGap,g0];rfl
  have g2 : jasmineGap e 2=81 := by rw [jasmineGap,g1];rfl
  have h0 : ¬JasminePossible e (jasmineGap e 0) := by
    rw [g0]
    exact jasmine_reject_height (p:=5) (by omega) (by decide) (by omega)
  have b1 : 2^(jasmineGap e 1+12)≤e :=
    ((jasmine_sieve D free 1 (by intro i hi;interval_cases i;exact h0)).resolve_left ok).2
  rw [g1] at b1
  refine Or.inr ⟨b1,?_⟩
  intro v
  have h1 : ¬JasminePossible e (jasmineGap e 1) := by
    rw [g1]
    exact jasmine_reject_height (p:=7) (by omega) (by decide) (by omega)
  have b2 : 2^(jasmineGap e 2+12)≤e :=
    ((jasmine_sieve D free 2 (by intro i hi;interval_cases i <;> assumption)).resolve_left ok).2
  rw [g2] at b2
  exact b2

#print axioms jasmine_seven
#print axioms jasmine_one

end FiveSeedForest
