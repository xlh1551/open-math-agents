import ZygophyllumComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def abtY (m D : ℕ) (J W L : ℤ) : ℤ :=
  (D:ℤ)^2*J^m-D*sldSeq J W L m+(-L)^m

def abtL (m t D C H a b : ℕ) : ℤ :=
  ((m*C+(m+t)*a:ℕ):ℤ)-((m*D*H+(m+t)*b:ℕ):ℤ)

theorem abt_norm {J W L : ℤ} {x : ZMod r}
    (poly : (J:ZMod r)*x^2=(W:ZMod r)*x+L) (power : x^m=(D:ZMod r)) :
    (J:ZMod r)^m*(abtY m D J W L:ZMod r)=0 := by
  let α := (J:ZMod r)*x
  let β := (W:ZMod r)-α
  have sum : α+β=W := by unfold β;ring
  have prod : α*β=(J:ZMod r)*(-(L:ZMod r)) := by
    unfold β α
    linear_combination -(J:ZMod r)*poly
  have first : (D:ZMod r)*(J:ZMod r)^m-α^m=0 := by
    unfold α
    rw [mul_pow,power,mul_comm,sub_self]
  have pair := congrArg (· ^ m) prod
  rw [mul_pow,mul_pow] at pair
  calc
    _ = ((D:ZMod r)*(J:ZMod r)^m-α^m)*((D:ZMod r)*(J:ZMod r)^m-β^m) := by
      unfold abtY
      push_cast
      rw [sld_seq_cast sum prod]
      linear_combination -pair
    _ = 0 := by rw [first,zero_mul]

theorem abt_vanish {J W L : ℤ} {x : ZMod r} [Fact r.Prime]
    (jn : (J:ZMod r)≠0) (poly : (J:ZMod r)*x^2=(W:ZMod r)*x+L)
    (power : x^m=(D:ZMod r)) : r∣(abtY m D J W L).natAbs := by
  have cast := (mul_eq_zero.mp (abt_norm poly power)).resolve_left (pow_ne_zero m jn)
  have dv := (CharP.intCast_eq_zero_iff (ZMod r) r _).mp cast
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv

theorem abt_scale (A J W L : ℤ) (m D : ℕ) :
    abtY m D (A*J) (A*W) (A*L)=A^m*abtY m D J W L := by
  unfold abtY
  rw [zph_seq_scale,←mul_neg,mul_pow,mul_pow]
  ring

theorem abt_div {J W L : ℤ} (j : (2:ℤ)^c∣J) (w : (2:ℤ)^c∣W)
    (l : (2:ℤ)^c∣L) (m D : ℕ) : (2^c)^m ∣ (abtY m D J W L).natAbs := by
  obtain ⟨J',rfl⟩ := j
  obtain ⟨W',rfl⟩ := w
  obtain ⟨L',rfl⟩ := l
  rw [abt_scale,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact dvd_mul_right _ _

theorem abt_growth {J W L : ℤ} (m D : ℕ) (jb : J.natAbs≤R)
    (wb : W.natAbs≤R) (lb : L.natAbs≤R) :
    (abtY m D J W L).natAbs≤(D^2+2*D*2^m+1)*R^m := by
  unfold abtY
  apply (Int.natAbs_add_le _ _).trans
  apply (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast]
  apply (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left jb m))
      (Nat.mul_le_mul_left D (zph_seq_bound m jb wb lb)))
    (Nat.pow_le_pow_left lb m)).trans
  exact le_of_eq (by rw [mul_pow (2:ℕ) R m];ring)

#print axioms abt_norm
#print axioms abt_vanish
#print axioms abt_scale
#print axioms abt_div
#print axioms abt_growth

end FiveSeedForest
