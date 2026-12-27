import ZygadenusComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def zphY (m : ℕ) (J W L : ℤ) : ℤ :=
  4*J^m-2*sldSeq J W L m+(-L)^m

def zphL (m C H a b : ℕ) : ℤ :=
  ((m*C+(m+1)*a:ℕ):ℤ)-((2*m*H+(m+1)*b:ℕ):ℤ)

theorem zph_norm {J W L : ℤ} {x : ZMod r}
    (poly : (J:ZMod r)*x^2=(W:ZMod r)*x+L) (power : x^m=2) :
    (J:ZMod r)^m*(zphY m J W L:ZMod r)=0 := by
  let α := (J:ZMod r)*x
  let β := (W:ZMod r)-α
  have sum : α+β=W := by unfold β;ring
  have prod : α*β=(J:ZMod r)*(-(L:ZMod r)) := by
    unfold β α
    linear_combination -(J:ZMod r)*poly
  have first : 2*(J:ZMod r)^m-α^m=0 := by
    unfold α
    rw [mul_pow,power,mul_comm,sub_self]
  have pair := congrArg (· ^ m) prod
  rw [mul_pow,mul_pow] at pair
  calc
    _ = (2*(J:ZMod r)^m-α^m)*(2*(J:ZMod r)^m-β^m) := by
      unfold zphY
      push_cast
      rw [sld_seq_cast sum prod]
      linear_combination -pair
    _ = 0 := by rw [first,zero_mul]

theorem zph_vanish {J W L : ℤ} {x : ZMod r} [Fact r.Prime]
    (jn : (J:ZMod r)≠0) (poly : (J:ZMod r)*x^2=(W:ZMod r)*x+L)
    (power : x^m=2) : r∣(zphY m J W L).natAbs := by
  have cast := (mul_eq_zero.mp (zph_norm poly power)).resolve_left (pow_ne_zero m jn)
  have dv := (CharP.intCast_eq_zero_iff (ZMod r) r _).mp cast
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv

theorem zph_seq_scale (A J W L : ℤ) (n : ℕ) :
    sldSeq (A*J) (A*W) (A*L) n=A^n*sldSeq J W L n := by
  induction n using sld_induct with
  | zero => simp only [sldSeq,pow_zero,one_mul]
  | one => simp only [sldSeq,pow_one]
  | step i ih ih' =>
    rw [sld_seq_step,ih',ih,sld_seq_step]
    ring

theorem zph_scale (A J W L : ℤ) (m : ℕ) :
    zphY m (A*J) (A*W) (A*L)=A^m*zphY m J W L := by
  unfold zphY
  rw [zph_seq_scale,←mul_neg,mul_pow,mul_pow]
  ring

theorem zph_div {J W L : ℤ} (j : (2:ℤ)^c∣J) (w : (2:ℤ)^c∣W)
    (l : (2:ℤ)^c∣L) (m : ℕ) : (2^c)^m ∣ (zphY m J W L).natAbs := by
  obtain ⟨J',rfl⟩ := j
  obtain ⟨W',rfl⟩ := w
  obtain ⟨L',rfl⟩ := l
  rw [zph_scale,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact dvd_mul_right _ _

#print axioms zph_norm
#print axioms zph_vanish
#print axioms zph_seq_scale
#print axioms zph_scale
#print axioms zph_div

end FiveSeedForest
