import ThymeSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z t : ℤ}

theorem thyme_distinct (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u])
    (mp : 0<m) (mu : m<u) (mr : m<r)
    (val : (q:ℤ)=(2^m-1:ℤ)^2+2^r)
    (eq : (q:ℤ) ≡ 1 [ZMOD (2:ℤ)^(m+1)] → y+1 ≡ 2^m-2^r [ZMOD (2:ℤ)^(m+1)]) : False := by
  have dr : (2:ℤ)^(m+1)∣2^r := pow_dvd_pow _ mr
  have q1 : (q:ℤ) ≡ 1 [ZMOD (2:ℤ)^(m+1)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [val,show (1:ℤ)-((2^m-1)^2+2^r)=2^(m+1)-2^(m+m)-2^r by rw [pow_succ,pow_add];ring]
    exact dvd_sub (dvd_sub (dvd_refl _) (pow_dvd_pow _ (by omega))) dr
  have step := ((q1.pow n).symm.mul_right y).trans (rev.of_dvd (pow_dvd_pow _ mu))
  rw [one_pow,one_mul] at step
  have st := step.add_right 1
  rw [neg_add_cancel] at st
  have dv := Int.modEq_zero_iff_dvd.mp ((eq q1).symm.trans st)
  have lower := Int.le_of_dvd (by positivity : (0:ℤ)<2^m) ((dvd_sub_left dr).mp dv)
  rw [pow_succ] at lower
  have : (0:ℤ)<2^m := by positivity
  omega

theorem thyme_left_unit (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u])
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (wp : 0<w) (lt : 2*w<u)
    (part : n=0 ∨ 3*w<u) (start : n=0 → y= -1)
    (eq : 1+x*z=(2:ℤ)^w*t) (norm : (q:ℤ)*t=2^(u-2*w)*x^2+z^2)
    (unit : t=1 ∧ -x=1) :
    n=0 ∧ u=3*w ∧ x= -1 := by
  obtain ⟨rfl,neg⟩ := unit
  have nx : x= -1 := by omega
  rw [nx,neg_one_mul,mul_one] at eq
  rw [nx,mul_one] at norm
  have zz : z=1-2^w := by omega
  rw [zz] at norm
  rw [nx,zz] at id
  have val : (q:ℤ)=(2^w-1:ℤ)^2+2^(u-2*w) := by linarith only [norm]
  have yy : y+1=2^w-2^(u-2*w) := by linarith only [id,val]
  rcases part with hn|far
  · have he : (2:ℤ)^w=2^(u-2*w) := by have := start hn;omega
    have en : (2:ℕ)^w=2^(u-2*w) := by exact_mod_cast he
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp en.le
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp en.ge
    exact ⟨hn,by omega,nx⟩
  exact False.elim (thyme_distinct rev wp (by omega) (by omega) val (fun _ => by rw [yy]))

theorem thyme_right_unit (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u])
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (rp : 0<r) (lt : 3*r<u) (split : w=u-r)
    (eq : 1+x*z=(2:ℤ)^r*t) (norm : (q:ℤ)*t=x^2+2^(u-2*r)*z^2)
    (unit : t=1 ∧ z=1) : False := by
  obtain ⟨rfl,rfl⟩ := unit
  rw [mul_one,mul_one] at eq
  rw [mul_one,one_pow,mul_one,show x=2^r-1 by omega] at norm
  apply thyme_distinct rev rp (by omega) (by omega) norm
  intro q1
  rw [mul_one] at id
  have step := (q1.mul_right x).sub (Int.modEq_zero_iff_dvd.mpr
    (pow_dvd_pow (2:ℤ) (show r+1≤w by omega)))
  rw [show (q:ℤ)*x-2^w=y by omega,one_mul,sub_zero] at step
  have drop : (2:ℤ)^r-2^(u-2*r) ≡ 2^r [ZMOD (2:ℤ)^(r+1)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [sub_sub_cancel]
    exact pow_dvd_pow _ (by omega)
  apply Int.ModEq.trans _ drop.symm
  simpa only [show x+1=2^r by omega] using step.add_right 1

#print axioms thyme_distinct
#print axioms thyme_left_unit
#print axioms thyme_right_unit

end FiveSeedForest
