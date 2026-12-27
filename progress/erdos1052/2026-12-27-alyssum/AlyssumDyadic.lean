import AlyssumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B D Z M δ N r m a b p : ℕ} {A C : Finset ℕ} {W : Finset (ℕ×ℕ)}

theorem aly_pair (ma : 0<m) (ap : 0<a) (bp : 0<b) (ab : a+b≤3*m) :
    (4:ℚ)/(3*m) ≤ (1:ℚ)/a+1/b := by
  have h : (a:ℚ)+b≤3*m := by exact_mod_cast ab
  have aa : (0:ℚ)<a := by exact_mod_cast ap
  have bb : (0:ℚ)<b := by exact_mod_cast bp
  have mm : (0:ℚ)<m := by exact_mod_cast ma
  field_simp
  nlinarith only [sq_nonneg ((a:ℚ)-b),mul_le_mul_of_nonneg_left h (add_pos aa bb).le]

theorem aly_half (mp : 0<m) :
    (2:ℚ)/3 ≤ ∑ n∈Ico m (2*m),(1:ℚ)/n := by
  have pairs := sum_le_sum (s:=Ico m (2*m)) (fun n hn => by
    obtain ⟨l,u⟩ := mem_Ico.mp hn
    exact aly_pair (a:=n) (b:=3*m-1-n) mp (by omega) (by omega) (by omega))
  have reflect := sum_Ico_reflect (fun n => (1:ℚ)/n) m
    (m:=2*m) (n:=3*m-1) (by omega)
  rw [show 3*m-1+1-2*m=m by omega,show 3*m-1+1-m=2*m by omega] at reflect
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*m-m=m by omega,
    sum_add_distrib,reflect] at pairs
  have eq : (m:ℚ)*(4/(3*m))=4/3 := by
    have pos : (0:ℚ)<m := by exact_mod_cast mp
    field_simp
  rw [eq] at pairs
  linarith only [pairs]

theorem aly_dyadic (r : ℕ) : 2*(r:ℚ)/3 ≤ alyH (2^r) := by
  have low (k : ℕ) : 2*(k:ℚ)/3 ≤ ∑ n∈Ico 1 ((2:ℕ)^k),(1:ℚ)/n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',←sum_Ico_consecutive (fun n => (1:ℚ)/n) (show 1≤(2:ℕ)^k from Nat.one_le_pow k 2 (by decide))
        (show (2:ℕ)^k≤2*2^k by omega),Nat.cast_succ]
      linarith only [ih,aly_half (show 0<(2:ℕ)^k by positivity)]
  unfold alyH
  exact (low r).trans (sum_le_sum_of_subset_of_nonneg
    (fun n hn => mem_Icc.mpr ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le⟩)
    (fun n _ _ => by positivity))

#print axioms aly_pair
#print axioms aly_half
#print axioms aly_dyadic

end FiveSeedForest
