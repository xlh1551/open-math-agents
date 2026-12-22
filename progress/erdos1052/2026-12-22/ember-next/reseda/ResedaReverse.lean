import QuassiaResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ} {x y z : ℤ}

theorem rd_run (H : RoseState u q v x (-1))
    (xp : 0<x) (cap : q<2^k) (strong : 4*2^u<q^2) (lx : x.natAbs<2^b)
    (up : 0<u) (kg : 2*k=u+g) (weight : MuWeight P Q q k g) (qp : 0<Q) (nv : n*u≤v) :
    ∃X Y : ℤ,RoseState u q (v-n*u) X Y ∧ X.natAbs*2^(n*u)<2^(b+n*k) ∧
      X.natAbs*2^(n*u)*P^(n-1)<2^(b+n*k)*Q^(n-1) ∧
      (n≠0 → (2:ℤ)^k*X≤(2:ℤ)^g*Y) ∧ (q:ℤ)^n*Y ≡ -1 [ZMOD (2:ℤ)^u] ∧ 0<X ∧ -1≤Y ∧ 2*Y≤(q:ℤ)*X := by
  induction n with
  | zero =>
    refine ⟨x,-1,by simpa using H,by simpa using lx,by simpa using lx,by simp,by simp,xp,le_rfl,?_⟩
    have : 0≤(q:ℤ)*x := by positivity
    omega
  | succ n ih =>
    rw [Nat.succ_mul] at nv
    obtain ⟨X,Y,S,ls,weighted,back,rev,xpos,ypos,cone⟩ := ih (by omega)
    have ur : u≤v-n*u := by omega
    have dv := rose_div S
    rw [min_eq_right ur] at dv
    obtain ⟨Z,id⟩ := dv
    obtain ⟨zp,zc,sz⟩ := gardenia_step xpos ypos cone cap strong le_rfl id ls
    have saved := mu_step xpos ypos cap id kg
    have step : Z.natAbs*2^((n+1)*u)*P^n<2^(b+(n+1)*k)*Q^n := by
      by_cases np : n=0
      · subst n
        simpa using sz
      exact mu_combine (mu_gain xpos zp cap id (back np) weight) weighted qp np
    rw [Nat.succ_mul,Nat.succ_mul,show v-(n*u+u)=v-n*u-u by omega,←add_assoc b]
    rw [Nat.succ_mul,Nat.succ_mul,←add_assoc b] at step
    refine ⟨Z,X,rose_step S up ur id,sz,step,fun _ => saved,?_,zp,by omega,zc⟩
    rw [pow_succ,mul_assoc]
    apply Int.ModEq.trans _ rev
    apply Int.ModEq.mul_left
    apply Int.modEq_iff_dvd.mpr
    rw [show Y-(q:ℤ)*X= -(2^u*Z) by linarith only [id]]
    exact dvd_neg.mpr (dvd_mul_right _ _)

theorem rd_reverse (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (xp : 0<x) (wu : w≤u)
    (inv : q*d ≡ 1 [MOD 2^u]) (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u]) :
    2^w∣x.natAbs+d^(n+1) := by
  have aux : (q:ℤ)*x ≡ y [ZMOD (2:ℤ)^w] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [id]
    exact dvd_mul_right _ _
  have h : (q:ℤ)^(n+1)*x ≡ -1 [ZMOD (2:ℤ)^w] := by
    rw [pow_succ,mul_assoc]
    exact (aux.mul_left _).trans (rev.of_dvd (pow_dvd_pow _ wu))
  have div : 2^w∣q^(n+1)*x.natAbs+1 := by
    have dv := Int.modEq_iff_dvd.mp h.symm
    rw [sub_neg_eq_add] at dv
    have cast : ((x.natAbs:ℤ))=x := by rw [Int.natCast_natAbs,abs_of_pos xp]
    rw [←cast] at dv
    exact_mod_cast dv
  have reduced := (inv.of_dvd (pow_dvd_pow 2 wu)).pow (n+1)
  apply Nat.modEq_zero_iff_dvd.mp
  calc
    x.natAbs+d^(n+1) ≡ (q*d)^(n+1)*x.natAbs+d^(n+1) [MOD 2^w] := by
      simpa using (reduced.symm.mul_right x.natAbs).add_right (d^(n+1))
    _ = (q^(n+1)*x.natAbs+1)*d^(n+1) := by rw [mul_pow];ring
    _ ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div _)

#print axioms rd_run
#print axioms rd_reverse

end FiveSeedForest
