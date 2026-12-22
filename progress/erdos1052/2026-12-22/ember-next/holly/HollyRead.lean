import HollyWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem holly_read (qp : 0<q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (ip : 0< i) (le : i+m≤u) :
    ∃z : ℕ,q*(f/2^i%2^m)≤2^m*z ∧ 2^m*z<q*(f/2^i%2^m+1) ∧
      1+2^(i+m)*z ≡ 0 [MOD q] := by
  have hit : q*f ≡ 1 [MOD 2^(i+m)] := by
    rw [mul_comm,←eq]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ le) _)
  obtain ⟨z,_,link⟩ := hazel_remainder qp hit (one_lt_pow₀ (by decide) (by omega))
  refine ⟨z,?_,?_,Nat.modEq_zero_iff_dvd.mpr (by rw [←link];exact dvd_mul_right _ _)⟩
  · have big : 1<2^i := one_lt_pow₀ (by decide) ip.ne'
    rw [pow_add,Nat.mod_mul,mul_add,mul_left_comm q (2^i),mul_assoc (2^i)] at link
    by_contra! bad
    have := Nat.mul_le_mul_left (2^i) (show 2^m*z+1≤q*(f/2^i%2^m) by omega)
    rw [mul_add,mul_one] at this
    omega
  have fit := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt f (by positivity : 0<2^i)) qp
  rw [pow_add,Nat.mod_mul,mul_add,mul_left_comm q (2^i),mul_assoc (2^i)] at link
  apply Nat.lt_of_mul_lt_mul_left (show 2^i*(2^m*z)<2^i*(q*(f/2^i%2^m+1)) from ?_)
  rw [mul_add q,mul_one,mul_add (2^i),mul_comm (2^i) q]
  omega

theorem holly_equal (width : q≤2^m) (lo : q*b≤2^m*x) (hi : 2^m*x<q*(b+1))
    (lo' : q*b≤2^m*y) (hi' : 2^m*y<q*(b+1)) : x=y := by
  rw [mul_add,mul_one] at hi hi'
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.mul_le_mul_left (2^m) (show x+1≤y from h)
    rw [mul_add,mul_one] at this
    omega
  · exact h
  have := Nat.mul_le_mul_left (2^m) (show y+1≤x from h)
  rw [mul_add,mul_one] at this
  omega

theorem holly_repeat (qp : 0<q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (width : q≤2^m) (ip : 0< i) (lt : i<j) (le : j+m≤u)
    (same : f/2^i%2^m=f/2^j%2^m) : q∣2^(j-i)-1 := by
  obtain ⟨x,l,h,c⟩ := holly_read (i:=i) (m:=m) qp eq ip (by omega)
  obtain ⟨y,l',h',c'⟩ := holly_read qp eq (by omega) le
  rw [same] at l h
  have xy := holly_equal width l h l' h'
  subst y
  have step := c.mul_left (2^(j-i))
  rw [mul_add,mul_one,mul_zero,←mul_assoc,←pow_add,show j-i+(i+m)=j+m by omega] at step
  have link := Nat.ModEq.add_right_cancel' (2^(j+m)*x) (c'.trans step.symm)
  exact (Nat.modEq_iff_dvd' (show 1≤2^(j-i) from Nat.succ_le_of_lt (by positivity))).mp link

#print axioms holly_read
#print axioms holly_equal
#print axioms holly_repeat

end FiveSeedForest
