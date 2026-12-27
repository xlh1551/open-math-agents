import AmaryllisMean
import AmaryllisKept
import AmaryllisPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B M δ N R r u v p : ℕ} {W : Finset (ℕ×ℕ)}

theorem amy_count (A : ℕ) (rp : 0<R) (odd : Odd R) :
    ((amyKept R A).card:ℚ) ≤ 2*(A+(R:ℚ))*alyEuler (16*R) := by
  have h : ((amyKept R A).card:ℚ) ≤ ((↑(A/R:ℕ):ℚ)+1)*(R.totient:ℚ) := by
    exact_mod_cast amy_kept A rp odd
  rw [amy_totient rp odd] at h
  have le : ((↑(A/R:ℕ):ℚ)+1)*R ≤ (A:ℚ)+R := by
    rw [add_mul,one_mul]
    exact_mod_cast Nat.add_le_add_right (Nat.div_mul_le_self A R) R
  have pos := aly_euler_pos (16*R)
  linarith only [h,mul_le_mul_of_nonneg_right le pos.le]

theorem amy_charge (R A : ℕ) (big : 4≤B)
    (cover : ∀ p : ℕ, p.Prime → p≤B → p∣M) :
    (∑ u∈amyKept R A,(amyF M (16*u+13)-1)) ≤ 64*(A:ℚ)/B := by
  have inj : Set.InjOn (fun u : ℕ => 16*u+13) ↑(amyKept R A) := by
    intro u _ v _ eq
    change 16*u+13=16*v+13 at eq
    omega
  have sub : (amyKept R A).image (fun u => 16*u+13) ⊆ Icc 1 (16*A) := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    have := mem_range.mp (mem_filter.mp hu).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [←sum_image (f:=fun n => amyF M n-1) inj]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => sub_nonneg.mpr (amy_one M n))).trans ?_
  refine (amy_mean (16*A) big cover).1.trans_eq ?_
  push_cast
  ring

theorem amy_total (rp : 0<R) (odd : Odd R) (big : 4≤B)
    (cover : ∀ p : ℕ, p.Prime → p≤B → p∣16*R)
    (rho : (10000:ℚ)≤B*alyEuler (16*R)) (large : 1000*R≤r) :
    (∑ u∈amyKept R (17*r/2),amyF (16*R) (16*u+13)) ≤
      (35/2:ℚ)*r*alyEuler (16*R) := by
  let A := 17*r/2
  have cost := amy_charge R A big cover
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at cost
  have low : 1000*(R:ℚ)≤r := by exact_mod_cast large
  have top : 2*(A:ℚ)≤17*r := by exact_mod_cast (show 2*A≤17*r by unfold A; omega)
  have pos := aly_euler_pos (16*R)
  have bp : (0:ℚ)<B := by exact_mod_cast (show 0<B by omega)
  have error : 64*(A:ℚ)/B ≤ (1/10:ℚ)*r*alyEuler (16*R) := by
    apply (div_le_iff₀ bp).mpr
    linarith only [top,mul_le_mul_of_nonneg_left rho (Nat.cast_nonneg (α:=ℚ) r),
      Nat.cast_nonneg (α:=ℚ) r]
  have count := amy_count A rp odd
  change (∑ u∈amyKept R A,amyF (16*R) (16*u+13)) ≤ _
  linarith only [cost,error,count,mul_le_mul_of_nonneg_right low pos.le,
    mul_le_mul_of_nonneg_right top pos.le,mul_nonneg (Nat.cast_nonneg (α:=ℚ) r) pos.le]

#print axioms amy_count
#print axioms amy_charge
#print axioms amy_total

end FiveSeedForest
