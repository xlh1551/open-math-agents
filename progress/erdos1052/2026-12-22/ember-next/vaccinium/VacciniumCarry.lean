import UrticaBlock

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vac_thirteen (H : RdoRun e d u g m t f x q a) : 13∣steBase d u a t := by
  have dv := (tri_phase H).2.1
  have ap := H.ap
  have sm := H.small
  have lg := H.main.large
  have gap : 2^11∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 11≤a+2-t)) _
  exact ursinia_gap H.bad (by decide) (by decide) (by omega) (by decide +kernel)
    (ste_one H).2.1 gap

theorem vac_shift (H : RdoRun e d u g m t f x q a) (deep : b+8<a)
    (zero : rdoV q m a (b+8)+256=2^(b+8)) (ie : i≤8) :
    rdoV q m a (b+i)=(2^b-1)*2^i := by
  have cut := (ste_cut (by omega : b+i≤b+8) deep H).2
  rw [show b+8-(b+i)=8-i by omega] at cut
  have eq : rdoV q m a (b+8)=(2^b-1)*2^i*2^(8-i) := by
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le ie,Nat.sub_mul,one_mul,←pow_add]
    omega
  rw [eq,Nat.mul_div_cancel _ (by positivity : 0<2^(8-i))] at cut
  exact cut.symm

theorem vac_table : ∀ b : Fin 60, 4∣b.val → 0<b.val → ∃ i : Fin 9,
    11∣(2^b.val-1)*2^i.val+1 ∨ 13∣(2^b.val-1)*2^i.val+1 := by decide +kernel

theorem vac_step (H : RdoRun e d u g m t f x q a) (deep : b+9<a) (dv : 4∣b)
    (bp : 0<b) (bl : b<60) (start : rdoV q m a b+1=2^b) :
    rdoV q m a (b+4)+1=2^(b+4) := by
  rcases urt_block H deep dv start with hit|zero
  · exact hit
  obtain ⟨i,pr⟩ := vac_table ⟨b,bl⟩ dv bp
  have ie : i.val≤8 := by have := i.isLt;omega
  have eq := vac_shift H (by omega : b+8<a) zero ie
  change 11∣(2^b-1)*2^i.val+1 ∨ 13∣(2^b-1)*2^i.val+1 at pr
  rw [←eq] at pr
  have ip : b+i.val<a := by omega
  rcases pr with pr|pr
  · exact (ste_avoid H ip (by decide) (by decide) (by decide) (ste_one H).2.2 pr).elim
  exact (ste_avoid H ip (by decide) (by decide) (by decide) (vac_thirteen H) pr).elim

theorem vac_extend (H : RdoRun e d u g m t f x q a) (endp : 4*k+5<a) (bound : k≤15) :
    rdoV q m a (4*k)+1=2^(4*k) := by
  have ap := H.ap
  induction k with
  | zero =>
    have cut := (ste_cut (by decide : 0≤1) (by omega) H).2
    rw [(ste_one H).1] at cut
    norm_num at cut ⊢
    omega
  | succ k ih =>
    rw [Nat.mul_succ]
    by_cases pos : 0<k
    · exact vac_step H (by omega) (dvd_mul_right _ _) (by omega) (by omega)
        (ih (by omega) (by omega))
    have z : k=0 := by omega
    subst k
    have lo := (ste_cut (by decide : 1≤4) (by omega) H).2
    rw [(ste_one H).1] at lo
    have digit := (ste_digits H (by omega : 4<a)).2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    norm_num
    omega

theorem vac_ones (H : RdoRun e d u g m t f x q a) : rdoU d a 27=2^27-1 := by
  have dv := (tri_phase H).2.1
  have ap := H.ap
  have full := vac_extend H (by omega : 4*7+5<a) (by decide)
  have pair := (rdo_pair H (by omega : 28<a)).2
  have top := (rdo_top H (by omega : 28<a)).2
  have cut := (ste_cut (by decide : 27≤28) (by omega) H).1
  norm_num at full cut ⊢
  omega

#print axioms vac_thirteen
#print axioms vac_shift
#print axioms vac_table
#print axioms vac_step
#print axioms vac_extend
#print axioms vac_ones

end FiveSeedForest
