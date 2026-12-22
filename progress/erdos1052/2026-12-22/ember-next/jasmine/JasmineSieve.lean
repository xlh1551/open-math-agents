import JasmineGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def jasmineGap (e : ℕ) : ℕ → ℕ
  | 0 => jasmineFirst e
  | i+1 => jasmineNext (jasmineGap e i)

theorem jasmine_progression (lower : jasmineFirst e≤g)
    (same : jasmineFirst e%16=g%16) (start : jasmineFirst e%3≠2)
    (three : g%3≠2) (actual : JasminePossible e g)
    (miss : ∀ i<t, ¬JasminePossible e (jasmineGap e i)) :
    jasmineGap e t≤g ∧ jasmineGap e t%16=g%16 ∧ jasmineGap e t%3≠2 := by
  induction t with
  | zero => exact ⟨lower,same,start⟩
  | succ t ih =>
    obtain ⟨l,p,x⟩ := ih (fun i hi => miss i (by omega))
    have ne : jasmineGap e t≠g := by
      intro eq
      exact miss t (by omega) (eq.symm ▸ actual)
    exact jasmine_next (by omega) p three x

theorem jasmine_sieve {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) (t : ℕ)
    (miss : ∀ i<t, ¬JasminePossible (padicValNat 2 n) (jasmineGap (padicValNat 2 n) i)) :
    let e := padicValNat 2 n
    let h := bayHeight d
    4*h+Nat.log 2 e≤e+15 ∨
      jasmineGap e t+4*h≤e+4 ∧ 2^(jasmineGap e t+12)≤e := by
  intro e h
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,three,cap,l,p,x,actual,_⟩ := jasmine_failure D free (Nat.lt_of_not_ge ok)
  have bound := (jasmine_progression l p x three actual miss).1
  have ht := fern_candidate D free
  have big := cassia_failure D free (Nat.lt_of_not_ge ok)
  unfold e h
  exact Or.inr ⟨by omega,(Nat.pow_le_pow_right (by decide : 0<2)
    (show jasmineGap (padicValNat 2 n) t+12≤Nat.log 2 (padicValNat 2 n) by omega)).trans
    (Nat.pow_log_le_self 2 (by omega))⟩

#print axioms jasmine_progression
#print axioms jasmine_sieve

end FiveSeedForest
