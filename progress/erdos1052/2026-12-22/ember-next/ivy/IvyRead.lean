import IvyLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_read (qp : 0<q) (low : x<2^i) (hit : q*f ≡ x [MOD 2^(i+m)]) :
    ∃z : ℕ,q*(f/2^i%2^m)≤2^m*z ∧ 2^m*z<q*(f/2^i%2^m+1) ∧
      x+2^(i+m)*z ≡ 0 [MOD q] := by
  obtain ⟨z,_,link⟩ := hazel_remainder qp hit (low.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right i m)))
  refine ⟨z,?_,?_,Nat.modEq_zero_iff_dvd.mpr (by rw [←link];exact dvd_mul_right _ _)⟩
  · rw [pow_add,Nat.mod_mul,mul_add,mul_left_comm q (2^i),mul_assoc (2^i)] at link
    by_contra! bad
    have := Nat.mul_le_mul_left (2^i) (show 2^m*z+1≤q*(f/2^i%2^m) by omega)
    rw [mul_add,mul_one] at this
    omega
  have fit := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt f (by positivity : 0<2^i)) qp
  rw [pow_add,Nat.mod_mul,mul_add,mul_left_comm q (2^i),mul_assoc (2^i)] at link
  apply Nat.lt_of_mul_lt_mul_left (show 2^i*(2^m*z)<2^i*(q*(f/2^i%2^m+1)) from ?_)
  rw [mul_add q,mul_one,mul_add (2^i),mul_comm (2^i) q]
  omega

theorem ivy_shift (odd : Odd N) (c : x+2^l*z ≡ 0 [MOD N])
    (d : x+2^j*y ≡ 0 [MOD N]) (off : j+s=l) : y ≡ 2^s*z [MOD N] := by
  have link := Nat.ModEq.add_left_cancel' x (d.trans c.symm)
  rw [←off,pow_add,mul_assoc] at link
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right j) link

theorem ivy_expand (base : 2^r=1+q*t) (k p z : ℕ) :
    z+2^(r*(k+p))*z ≡ 2^(r*k)*z+2^(r*p)*z+q^2*(k*p*t^2*z) [MOD q^3] := by
  obtain ⟨y,ky⟩ := hazel_binomial (q*t) k
  obtain ⟨w,pw⟩ := hazel_binomial (q*t) p
  rw [mul_add r k p,pow_add,pow_mul,pow_mul,base,ky,pw]
  let X := (1+k*(q*t)+(q*t)^2*y)*z+(1+p*(q*t)+(q*t)^2*w)*z+q^2*(k*p*t^2*z)
  have eq : z+(1+k*(q*t)+(q*t)^2*y)*(1+p*(q*t)+(q*t)^2*w)*z =
      X+q^3*((k*w+p*y+q*t*y*w)*t^3*z) := by unfold X;ring
  rw [eq]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

theorem ivy_close (mod : b*y ≡ b*x [MOD N]) (width : 2*b≤2^m)
    (le : x≤y) (short : 2^m*y<2^m*x+2*N) (bp : 0<b) : x=y := by
  by_contra ne
  have lt := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne le ne) bp
  have hit := (Nat.modEq_iff_dvd' lt.le).mp mod.symm
  have span := Nat.le_of_dvd (by omega : 0<b*y-b*x) hit
  have size := Nat.mul_le_mul_right (y-x) width
  rw [mul_assoc,Nat.mul_sub b,Nat.mul_sub (2^m)] at size
  omega

#print axioms ivy_read
#print axioms ivy_shift
#print axioms ivy_expand
#print axioms ivy_close

end FiveSeedForest
