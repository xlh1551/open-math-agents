import AnagallisBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def angTest (d : ℕ) (z : ℕ×ℕ) : ℚ :=
  if z.1^2+z.1+1 ≡ 0 [MOD d] then 1 else 0

theorem ang_per (d : ℕ) : AlnPeriodic d (angTest d) := by
  intro z w hz _
  have eq := ((hz.pow 2).add hz).add_right 1
  unfold angTest
  simp only [show (z.1^2+z.1+1 ≡ 0 [MOD d]) ↔ (w.1^2+w.1+1 ≡ 0 [MOD d]) from
    ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩]

theorem ang_sum (d : ℕ) :
    ∑ z∈alnBox d,angTest d z = (d:ℚ)*(angRoots d).card := by
  rw [alnBox,sum_product]
  change (∑ x∈range d,∑ _y∈range d,if x^2+x+1 ≡ 0 [MOD d] then (1:ℚ) else 0) = _
  simp only [sum_const,card_range,nsmul_eq_mul]
  rw [←Finset.mul_sum,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem ang_joint (S : Finset ℕ) (prime : ∀ p∈S,Nat.Prime p) (z : ℕ×ℕ) :
    (∏ p∈S,angTest p z) = angTest (∏ p∈S,p) z := by
  induction S using Finset.induction_on with
  | empty => simp [angTest,Nat.modEq_one]
  | @insert p S hp ih =>
    have rest (q : ℕ) (hq : q∈S) := prime q (mem_insert_of_mem hq)
    have co : p.Coprime (∏ q∈S,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes (prime p (mem_insert_self _ _)) (rest q hq)).mpr
        (fun eq => hp (eq.symm ▸ hq))
    rw [prod_insert hp,prod_insert hp,ih rest]
    simp only [angTest,←Nat.modEq_and_modEq_iff_modEq_mul co]
    by_cases h : z.1^2+z.1+1 ≡ 0 [MOD p] <;> simp [h]

theorem ang_crt (S : Finset ℕ) (prime : ∀ p∈S,Nat.Prime p) :
    (angRoots (∏ p∈S,p)).card = ∏ p∈S,(angRoots p).card := by
  have h := aln_product S angTest prime (fun p _ => ang_per p)
  simp only [ang_joint S prime,ang_sum] at h
  rw [prod_mul_distrib,←Nat.cast_prod,←Nat.cast_prod] at h
  have pos : 0<∏ p∈S,p := prod_pos fun p hp => (prime p hp).pos
  have nz : ((∏ p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast pos.ne'
  have result := mul_left_cancel₀ nz h
  exact_mod_cast result

#print axioms ang_per
#print axioms ang_sum
#print axioms ang_joint
#print axioms ang_crt

end FiveSeedForest
