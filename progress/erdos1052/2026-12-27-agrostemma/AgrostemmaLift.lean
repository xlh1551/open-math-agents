import AgrostemmaNorm
import Mathlib.Data.Nat.GCD.BigOperators

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {X Y i j p : ℕ} {F : Finset ℕ} {b : ℕ → ℕ}

theorem ags_congr (left : X ≡ i [MOD p]) (right : Y ≡ j [MOD p]) :
    agsNorm X Y ≡ agsNorm i j [MOD p] := by
  have u := left.mul_left 8
  have v := (right.mul_left 8).add_right 1
  exact ((u.pow 2).add (u.mul v)).add (v.pow 2)

theorem ags_lift (M : ℕ) (ok : ∀p∈F,p.Prime ∧ 0<b p ∧ b p<p)
    (small : ∀p∈F,p≤3 → b p=1) :
    ∃ X Y : ℕ, M<Y ∧ Y≤M+(∏p∈F,p) ∧ X<(∏p∈F,p)*(8*Y+1) ∧
      Nat.Coprime (8*X) (8*Y+1) ∧ ∀p∈F, agsNorm X Y ≡ b p [MOD p] := by
  have primes (p : ℕ) (hp : p∈F) := (ok p hp).1
  have reps (p : ℕ) : ∃ i j : ℕ, p∈F →
      agsNorm i j ≡ b p [MOD p] ∧ ¬p∣8*j+1 := by
    by_cases hp : p∈F
    · obtain ⟨pp,pos,lt⟩ := ok p hp
      obtain ⟨i,j,hit⟩ := ags_local pp pos lt (small p hp)
      exact ⟨i,j,fun _ => hit⟩
    exact ⟨0,0,fun h => (hp h).elim⟩
  choose i j localHit using reps
  obtain ⟨Y,lo,hi,right⟩ := agr_crt_interval F j M primes
  obtain ⟨Z,_,_,left⟩ := agr_crt_interval F i 0 primes
  let P := ∏p∈F,p
  have pos : 0<P := prod_pos fun p hp => (primes p hp).pos
  have co : Nat.Coprime P (8*Y+1) := by
    unfold P
    refine Nat.coprime_prod_left_iff.mpr ?_
    intro p hp
    apply (primes p hp).coprime_iff_not_dvd.mpr
    intro dv
    have v := ((right p hp).mul_left 8).add_right 1
    exact (localHit p hp).2 (Nat.modEq_zero_iff_dvd.mp
      (v.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)))
  let c := Nat.chineseRemainder co Z 1
  have cap : c.val<P*(8*Y+1) :=
    Nat.chineseRemainder_lt_mul co Z 1 pos.ne' (by omega)
  have unit : Nat.Coprime c.val (8*Y+1) :=
    Nat.coprime_of_mul_modEq_one 1 (by rw [mul_one];exact c.property.2)
  have two : Nat.Coprime 2 (8*Y+1) := Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (by omega))
  have eight : Nat.Coprime 8 (8*Y+1) := two.pow_left 3
  refine ⟨c.val,Y,lo,hi,cap,eight.mul_left unit,?_⟩
  intro p hp
  have pv : p∣P := dvd_prod_of_mem (fun r : ℕ => r) hp
  have l := (c.property.1.of_dvd pv).trans (left p hp)
  exact (ags_congr l (right p hp)).trans (localHit p hp).1

#print axioms ags_congr
#print axioms ags_lift

end FiveSeedForest
