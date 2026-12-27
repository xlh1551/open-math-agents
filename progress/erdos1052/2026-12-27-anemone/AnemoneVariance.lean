import AnemoneMoments
import AnemoneChebyshev

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def anmScore (S : Finset ℕ) (M j i : ℕ) : ℚ :=
  ∑ p∈S, anmZ M j p i

-- The expansion of the centered square follows the box argument of AlnusReceiver.
theorem anm_double (S : Finset ℕ) (M j J : ℕ) :
    (∑ i∈Icc 1 J,(anmScore S M j i-(∑ p∈S,angRate p))^2) =
    ∑ p∈S,∑ q∈S,∑ i∈Icc 1 J,(anmZ M j p i-angRate p)*(anmZ M j q i-angRate q) := by
  have row (i : ℕ) : (anmScore S M j i-(∑ p∈S,angRate p))^2 =
      ∑ p∈S,∑ q∈S,(anmZ M j p i-angRate p)*(anmZ M j q i-angRate q) := by
    rw [anmScore,←sum_sub_distrib,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [sum_congr rfl (fun i (_ : i∈Icc 1 J) => row i),sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem anm_total (S : Finset ℕ) (J : ℕ) :
    (∑ p∈S,∑ q∈S,((if p=q then 2*(J:ℚ)*angRate p else 0)+8)) =
      2*(J:ℚ)*(∑ p∈S,angRate p)+8*(S.card:ℚ)^2 := by
  have row (p : ℕ) (hp : p∈S) :
      (∑ q∈S,((if p=q then 2*(J:ℚ)*angRate p else 0)+8)) =
      2*(J:ℚ)*angRate p + (S.card:ℚ)*8 := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    simp [hp]
  rw [sum_congr rfl row,sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul]
  ring

theorem anm_variance {M r : ℕ} (S : Finset ℕ)
    (pr : ∀ p∈S,Nat.Prime p ∧ 8192≤p ∧ p≤2^(2*r)) (pm : ∀ p∈S,¬p∣M) (j J : ℕ) :
    (∑ i∈Icc 1 J,(anmScore S M j i-(∑ p∈S,angRate p))^2) ≤
    2*(J:ℚ)*(∑ p∈S,angRate p)+8*(S.card:ℚ)^2 := by
  rw [anm_double,←anm_total]
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  exact anm_center (pr p hp).1 (pm p hp) (pr p hp).2.1
    (pr q hq).1 (pm q hq) (pr q hq).2.1

theorem anm_exception {M r J : ℕ} (S : Finset ℕ)
    (pr : ∀ p∈S,Nat.Prime p ∧ 8192≤p ∧ p≤2^(2*r)) (pm : ∀ p∈S,¬p∣M)
    (large : 2^21 ≤ Nat.log 2 r) (size : 2^(64*r)≤J) (j : ℕ) :
    40*(anmUpper (anmScore S M j) J (Nat.log 2 r)).card ≤ J := by
  have sub : S⊆Icc 1 (2^(2*r)) := by
    intro p hp
    exact mem_Icc.mpr ⟨(pr p hp).1.pos,(pr p hp).2.2⟩
  have card : S.card≤2^(2*r) := by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card sub
  have sq : S.card^2≤J := calc
    _ ≤ (2^(2*r))^2 := Nat.pow_le_pow_left card _
    _ ≤ 2^(64*r) := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ J := size
  have sqQ : (S.card:ℚ)^2≤J := by exact_mod_cast sq
  have logQ : (8:ℚ)≤Nat.log 2 r := by exact_mod_cast (show 8≤Nat.log 2 r by omega)
  have small := andm_mean S pr (by omega)
  apply anm_chebyshev large small
  have jn : (0:ℚ)≤J := Nat.cast_nonneg _
  linarith only [anm_variance S pr pm j J,sqQ,mul_le_mul_of_nonneg_left small jn,
    mul_le_mul_of_nonneg_left logQ jn,jn]

#print axioms anm_double
#print axioms anm_total
#print axioms anm_variance
#print axioms anm_exception

end FiveSeedForest
