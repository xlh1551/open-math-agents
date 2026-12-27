import SolidagoDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {d n i j : ℕ} {J W L s : ℤ}

theorem tgt_seq_product (J W L : ℤ) (i n : ℕ) :
    sldSeq J W L i*sldSeq J W L (n+i)=
      sldSeq J W L (n+2*i)+(-(J*L))^i*sldSeq J W L n := by
  let w := sldSeq J W L
  have step : ∀ t, w (t+2)=W*w (t+1)+J*L*w t := sld_seq_step J W L
  refine sld_induct (P:=fun k => ∀ a, w k*w (a+k)=w (a+2*k)+(-(J*L))^k*w a)
    ?_ ?_ ?_ i n
  · intro a
    rw [show w 0=2 by rfl]
    simp only [Nat.mul_zero,Nat.add_zero,pow_zero,one_mul]
    ring
  · intro a
    rw [show w 1=W by rfl,Nat.mul_one,step a,pow_one]
    ring
  intro k ih ih' a
  rw [step k,add_mul,mul_assoc W,mul_assoc (J*L)]
  rw [show a+(k+2)=a+1+(k+1) by omega,ih' (a+1),
    show a+1+(k+1)=a+2+k by omega,ih (a+2)]
  rw [show a+2*(k+2)=a+2+2*k+2 by omega,step (a+2+2*k),
    show a+1+2*(k+1)=a+2+2*k+1 by omega,step a]
  simp only [pow_succ]
  ring

theorem tgt_seq_double (J W L : ℤ) (d : ℕ) :
    sldSeq J W L (2*d)=(sldSeq J W L d)^2-2*(-(J*L))^d := by
  have eq := tgt_seq_product J W L d 0
  rw [Nat.zero_add,Nat.zero_add,show sldSeq J W L 0=2 by rfl] at eq
  rw [sq,eq]
  ring

theorem tgt_form_double (s J W L : ℤ) (d : ℕ) :
    sldForm (2*d) s J W L=(J^d+s*(-L)^d)^2-s*(sldSeq J W L d)^2 := by
  unfold sldForm
  rw [tgt_seq_double,show -(J*L)=J*(-L) by ring,mul_pow,Nat.mul_comm 2 d,
    pow_mul,pow_mul]
  ring

theorem tgt_form_factor (z J W L : ℤ) (d : ℕ) :
    sldForm (2*d) (z^2) J W L=sldForm d z J W L*sldForm d (-z) J W L := by
  rw [tgt_form_double]
  unfold sldForm
  ring

#print axioms tgt_seq_product
#print axioms tgt_seq_double
#print axioms tgt_form_double
#print axioms tgt_form_factor

end FiveSeedForest
