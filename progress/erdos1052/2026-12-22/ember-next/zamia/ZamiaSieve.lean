import ZamiaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def zamiaSift (E D N X : ℕ) : Finset ℕ :=
  (range N).filter fun x => ∀p≤X,Nat.Prime p → ¬p∣E+D*(x+1)

theorem zamia_omit (D : ℕ) : zephyrOmit (D+4) = 6*D := by
  unfold zephyrOmit
  omega

theorem zamia_sieve (pos : 0<X) (size : 64*X^4≤N) (E D : ℕ) :
    ((zamiaSift E D N X).card:ℚ)*aniseFree X (D+4) ≤ (65/64)*N := by
  refine zamia_bound (E:=E) (D:=D) (A:=zamiaSift E D N X) (B:=zephyrDivisors X (D+4))
    (filter_subset _ _) (filter_subset _ _) ?_ ?_ (zephyr_one pos _) size
  · intro b hb
    obtain ⟨_,sq,co⟩ := mem_filter.mp hb
    rw [zamia_omit] at co
    refine ⟨sq,fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,?_⟩⟩
    exact (co.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)).of_dvd_right (dvd_mul_left D 6)
  intro x hx
  exact (mem_filter.mp hx).2

theorem zamia_mass (pos : 0<D) (r : ℕ) :
    (r:ℚ) ≤ 4*aniseSigma (6*D)*aniseFree (2^r) (D+4) := by
  have nz : zephyrOmit (D+4)≠0 := by rw [zamia_omit]; positivity
  have fst := (anise_dyadic r).trans (anise_first nz (2^r))
  have up := fst.trans (mul_le_mul_of_nonneg_right (anise_square_le (2^r))
    (mul_nonneg (anise_sigma_nonneg _) (anise_free_nonneg _ _)))
  rw [zamia_omit] at up
  linarith

theorem zamia_survivors (pos : 0<D) (size : 64*(2^r)^4≤N) (E : ℕ) :
    (r:ℚ)*(zamiaSift E D N (2^r)).card ≤ (65/16)*aniseSigma (6*D)*N := by
  have le := zamia_sieve (by positivity) size E D
  have h := anise_sigma_nonneg (6*D)
  apply (mul_le_mul_of_nonneg_right (zamia_mass pos r)
    (Nat.cast_nonneg (α:=ℚ) (zamiaSift E D N (2^r)).card)).trans
  rw [mul_assoc,mul_comm (aniseFree _ _)]
  exact (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)

theorem zamia_six : aniseSigma 6=2 := by
  unfold aniseSigma
  rw [show Nat.divisors 6={1,2,3,6} by decide]
  norm_num

theorem zamia_sigma (pos : 0<D) : 2 ≤ aniseSigma (6*D) := by
  rw [←zamia_six]
  exact sum_le_sum_of_subset_of_nonneg
    (Nat.divisors_subset_of_dvd (by positivity : 6*D≠0) (dvd_mul_right 6 D))
    (fun _ _ _ => by positivity)

#print axioms zamia_omit
#print axioms zamia_sieve
#print axioms zamia_mass
#print axioms zamia_survivors
#print axioms zamia_six
#print axioms zamia_sigma

end FiveSeedForest
