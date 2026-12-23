import IlexDouble

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ile_change (H : DorRun e d u g m t f x q a) :
    ∃ b, 0<b ∧ 2*b<a ∧ 4∣b ∧ rdoV q m a b+1=2^b ∧
      rdoV q m a (b+8)+256=2^(b+8) := by
  have ap := H.ap
  have da : 8∣a := (by decide : 8∣68049921139200).trans (heb_phase H).2.1
  by_contra no
  have ext : ∀ k, 8*k≤a → rdoV q m a (4*k)+1=2^(4*k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact heb_extend H (by omega) (by decide)
    | succ k ih =>
      intro hk
      by_cases pos : 0<k
      · have first := ih (by omega)
        rw [Nat.mul_succ]
        rcases dor_urt_block H (by omega : 4*k+9<a) (dvd_mul_right _ _) first with yes|stop
        · exact yes
        exact (no ⟨4*k,by omega,by omega,dvd_mul_right _ _,first,stop⟩).elim
      have kz : k=0 := by omega
      subst k
      exact heb_extend H (by omega) (by decide)
  have full := ext (a/8) (by omega)
  have hit := ile_high H (by omega) (by omega) full
  have small := ile_short H (by omega) hit
  omega

theorem ile_reduce (cycle : 2^60 ≡ 1 [MOD p])
    (dv : p∣(2^(b%60)-1)*2^i+1) : p∣(2^b-1)*2^i+1 := by
  have phase := wei_reduce cycle (rfl : b%60=b%60)
  have reduced := Nat.ModEq.sub_right (by exact Nat.succ_le_of_lt (by positivity) : 1≤(2:ℕ)^b)
    (by exact Nat.succ_le_of_lt (by positivity) : 1≤(2:ℕ)^(b%60)) phase
  exact Nat.modEq_zero_iff_dvd.mp
    (((reduced.mul_right (2^i)).add_right 1).trans dv.modEq_zero_nat)

theorem ile_sixty (H : DorRun e d u g m t f x q a)
    (deep : b+8<a) (dv : 4∣b) (stop : rdoV q m a (b+8)+256=2^(b+8)) : 60∣b := by
  by_contra no
  have pos : 0<b%60 := by omega
  obtain ⟨i,h⟩ := vac_table ⟨b%60,by omega⟩ (by dsimp;omega) pos
  have ie : i.val≤8 := by have := i.isLt;omega
  have eq := dor_vac_shift H deep stop ie
  have ip : b+i.val<a := by omega
  dsimp only at h
  rcases h with h|h
  · have dd := ile_reduce (by decide : 2^60 ≡ 1 [MOD 11]) h
    rw [←eq] at dd
    exact dor_ste_avoid H ip (by decide) (by decide) (by decide) (dor_ste_one H).2.2 dd
  have dd := ile_reduce (by decide : 2^60 ≡ 1 [MOD 13]) h
  rw [←eq] at dd
  exact dor_ste_avoid H ip (by decide) (by decide) (by decide) (dor_vac_thirteen H) dd

theorem ile_switch (H : DorRun e d u g m t f x q a) :
    ∃ b, 0<b ∧ b+528<a ∧ 60∣b ∧ 132910002225*b<2*a ∧ rdoU d a (b-1)=2^(b-1)-1 ∧
      rdoV q m a b+1=2^b ∧ rdoV q m a (b+1)=(2^b-1)*2^1 := by
  obtain ⟨b,pos,early,dv,full,stop⟩ := ile_change H
  have ap := H.ap
  have big := Nat.le_of_dvd (by omega : 0<a) (dor_wei_phase H).2.1
  have pre := ile_high H pos (by omega) full
  have small := ile_short H (by omega) pre
  rw [Nat.sub_add_cancel pos] at small
  exact ⟨b,pos,by omega,ile_sixty H (by omega) dv stop,small,pre,full,
    dor_vac_shift H (by omega) stop (by decide)⟩

#print axioms ile_change
#print axioms ile_reduce
#print axioms ile_sixty
#print axioms ile_switch

end FiveSeedForest
