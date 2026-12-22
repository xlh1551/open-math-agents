import LindenChoose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem linden_double (dp : 0<d) (short : 2^255*d<N) (cap : N≤2^(3*r)) :
    ∃w : ℕ,w≤3*r ∧ N≤2^255*(2^w*d) ∧ 2^254*(2^w*d)<N := by
  have ex : ∃w : ℕ,N≤2^255*(2^w*d) := by
    have := Nat.le_mul_of_pos_right (2^(3*r)) dp
    exact ⟨3*r,by omega⟩
  let w := Nat.find ex
  have fit : w≤3*r := Nat.find_min' ex (by have := Nat.le_mul_of_pos_right (2^(3*r)) dp;omega)
  have low : N≤2^255*(2^w*d) := Nat.find_spec ex
  refine ⟨w,fit,low,?_⟩
  have pos : 0<w := Nat.pos_of_ne_zero (by intro h;rw [h,pow_zero,one_mul] at low;omega)
  have high : 2^255*(2^(w-1)*d)<N :=
    lt_of_not_ge (Nat.find_min ex (show w-1<w by omega))
  rw [show w=w-1+1 by omega,pow_succ' (2:ℕ) (w-1),mul_assoc (2:ℕ) (2^(w-1))]
  omega

theorem linden_disjoint (z1 : 2^255*elmDistance A B<N)
    (lo : N≤2^255*(M*elmDistance x y)) (hi : 4*(M*elmDistance x y)<N)
    (hit : B+M*x ≡ A+M*y [MOD N]) : False := by
  have lt : elmDistance A B<M*elmDistance x y := by omega
  unfold elmDistance at *
  rw [mul_add M,Nat.mul_sub M,Nat.mul_sub M] at lo hi lt
  have mod := hit.mul_left 1
  have same : A+M*y=B+M*x := by
    rcases le_total (A+M*y) (B+M*x) with le|le
    · exact ivy_close mod (by decide : 2*1≤2^1) le (by omega) (by decide)
    exact (ivy_close mod.symm (by decide : 2*1≤2^1) le (by omega) (by decide)).symm
  omega

#print axioms linden_double
#print axioms linden_disjoint

end FiveSeedForest
