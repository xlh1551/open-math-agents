import LindenDistance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def sorrelFiber (M w : ℕ) : Finset ℕ :=
  (range (M+1)).filter fun q => q*(2*w+1) ≡ 1 [MOD 2^(ivyWidth M+1)]

def sorrelQ (M : ℕ) := (ivyWords (ivyWidth M)).biUnion (sorrelFiber M)

theorem sorrel_fiber (M w : ℕ) : (sorrelFiber M w).card≤1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨al,ac⟩ := mem_filter.mp ha
  obtain ⟨bl,bc⟩ := mem_filter.mp hb
  have cop : Nat.Coprime (2^(ivyWidth M+1)) (2*w+1) :=
    (Nat.coprime_two_right.mpr (show Odd (2*w+1) from ⟨w,rfl⟩)).symm.pow_left _
  have hit := Nat.ModEq.cancel_right_of_coprime cop (ac.trans bc.symm)
  have width := ivy_width M
  have := mem_range.mp al
  have := mem_range.mp bl
  have : 0<2^ivyWidth M := by positivity
  exact hit.eq_of_lt_of_lt (by rw [pow_succ];omega) (by rw [pow_succ];omega)

theorem sorrel_count (M : ℕ) : (sorrelQ M).card≤ ivySize M := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=ivyWords (ivyWidth M)) (fun w _ => sorrel_fiber M w)).trans
  rw [sum_const,smul_eq_mul,mul_one]
  have := ivy_size M
  omega

theorem sorrel_word (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (legal : Ivy (f-1)) (cap : q≤M) (big : 20*M<2^u) : q∈sorrelQ M := by
  have width : 2^ivyWidth M<4*M := by
    have h : 1<2*M := by omega
    have fit := Nat.pow_pred_clog_lt_self (by decide : 1<2) h
    have low := Nat.clog_pos (by decide : 1<2) h
    unfold ivyWidth
    rw [←Nat.succ_pred_eq_of_pos low,pow_succ]
    omega
  have room : ivyWidth M+1≤u :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by rw [pow_succ];omega)
  have odd := ivy_odd eq (by omega)
  refine mem_biUnion.mpr ⟨_,ivy_block legal odd (ivyWidth M) (by decide : 0<1),
    mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  have tail : f ≡ 2*(f/2^1%2^ivyWidth M)+1 [MOD 2^(ivyWidth M+1)] := by
    rw [pow_one,add_comm (ivyWidth M),pow_add,pow_one]
    have hit := Nat.mod_modEq f (2*2^ivyWidth M)
    rw [Nat.mod_mul,Nat.odd_iff.mp odd,add_comm 1] at hit
    exact hit.symm
  apply (tail.symm.mul_left q).trans
  rw [mul_comm,←eq]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ room) _)

theorem sorrel_three (h : Ivy z) : 3∣z := by
  induction h with
  | zero => exact dvd_zero _
  | even _ ih => exact dvd_mul_of_dvd_right ih _
  | ones _ ih => exact dvd_add (dvd_mul_of_dvd_right ih _) (by decide)

#print axioms sorrel_fiber
#print axioms sorrel_count
#print axioms sorrel_word
#print axioms sorrel_three

end FiveSeedForest
