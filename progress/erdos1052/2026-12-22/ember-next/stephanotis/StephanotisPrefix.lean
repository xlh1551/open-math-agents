import RhodoraInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def steBase (d u a t : ℕ) := 2^(a+2-t)*((d-1)/2^u)

theorem ste_cut (lo : i≤k) (hi : k<a) (H : RdoRun e d u g m t f x q a) :
    rdoU d a k/2^(k-i)=rdoU d a i ∧ rdoV q m a k/2^(k-i)=rdoV q m a i := by
  have rm := H.room
  have sz := H.size
  have ap := H.ap
  have p : 0<2^(k-i) := by positivity
  have top : jsnTop d (bayWidth d) (bayHeight d) (a+k)/2^(k-i)=
      jsnTop d (bayWidth d) (bayHeight d) (a+i) := by
    unfold jsnTop
    rw [Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-(a+k)+(k-i)=bayWidth d-bayHeight d-(a+i) by omega]
  have bot : jsnBottom q m (a+k+1)/2^(k-i)=jsnBottom q m (a+i+1) := by
    unfold jsnBottom
    rw [Nat.div_div_eq_div_mul,←pow_add,show m-(a+k+1)+(k-i)=m-(a+i+1) by omega]
  rw [(rdo_top H hi).1,(rdo_top H (lo.trans_lt hi)).1,
    show 2^(a+k)=2^(k-i)*2^(a+i) by rw [←pow_add,show k-i+(a+i)=a+k by omega],
    add_comm _ (rdoU d a k),Nat.add_mul_div_left _ _ p] at top
  rw [(rdo_pair H hi).1,(rdo_pair H (lo.trans_lt hi)).1,
    show 2^(a+k-1)=2^(k-i)*2^(a+i-1) by rw [←pow_add,show k-i+(a+i-1)=a+k-1 by omega],
    add_comm _ (rdoV q m a k),Nat.add_mul_div_left _ _ p] at bot
  omega

theorem ste_low (H : RdoRun e d u g m t f x q a) (ip : i<a) :
    (d-1)/2^(m-(a+i+1))=2^i*steBase d u a t+rdoV q m a i := by
  have rm := H.room
  have ap := H.ap
  have ux := H.main.ux
  have off := H.main.offset
  have table := (lcd_table H.main H.small).2
  obtain ⟨quot,_⟩ := mnd_low H.main H.small
  have base := nerine_shift H.main.main (show bayWidth d-x=u+0 by omega)
  rw [pow_zero,one_mul,one_mul,quot] at base
  have lift := congrArg (2^(a+2-t+i)*·) base
  rw [mul_add,mul_add,←pow_add 2 _ (t-3),show a+2-t+i+(t-3)=a+i-1 by omega] at lift
  have low := nerine_shift H.main.main (show bayWidth d-x=m-(a+i+1)+(a+2-t+i) by omega)
  have bot := (rdo_pair H ip).1
  unfold jsnBottom at bot
  rw [bot] at low
  unfold steBase
  rw [←mul_assoc,←pow_add,add_comm i (a+2-t)]
  omega

theorem ste_digits (H : RdoRun e d u g m t f x q a) (ip : i<a) :
    endiveDigit ((2^i-1-rdoU d a i)%15)=true ∧ endiveDigit (rdoV q m a i%15)=true := by
  have rm := H.room
  have sz := H.size
  have hc := H.main.main.hc
  have dv := H.dv
  obtain ⟨top,bound⟩ := rdo_top H ip
  have high := jsn_high H.main.band (by omega : bayWidth d=bayWidth d-bayHeight d+bayHeight d)
    H.main.odd (by omega : a+i≤bayWidth d-bayHeight d)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) (a+i)=_)
  have cycle : 2^(a+i) ≡ 2^i [MOD 15] := by
    unfold Nat.ModEq
    rw [nerine_cycle (a+i),nerine_cycle i,show (a+i)%4=i%4 by omega]
  have eq : 2^i-1-rdoU d a i+(jsnTop d (bayWidth d) (bayHeight d) (a+i)+1) ≡
      2^(a+i+1) [MOD 15] := by
    rw [top,pow_succ]
    unfold Nat.ModEq at cycle ⊢
    omega
  rw [endive_diff eq] at high
  have low := endive_digit H.main.band.legal (m-(a+i+1))
  rw [ste_low H ip] at low
  have ym := (mnd_low H.main H.small).2
  have zm : steBase d u a t ≡ 0 [MOD 15] := by
    unfold steBase
    simpa only [mul_zero] using
      (show (d-1)/2^u ≡ 0 [MOD 15] from ym).mul_left (2^(a+2-t))
  have lm := (zm.mul_left (2^i)).add_right (rdoV q m a i)
  rw [mul_zero,zero_add] at lm
  unfold Nat.ModEq at lm
  rw [lm] at low
  exact ⟨high,low⟩

theorem ste_one (H : RdoRun e d u g m t f x q a) :
    rdoV q m a 1=1 ∧ (d-1)/2^(m-(a+1))=steBase d u a t ∧ 11∣steBase d u a t := by
  have ap := H.ap
  have sm := H.small
  have ip : 1<a := by omega
  have after := H.after
  have top := (rdo_top H ip).1
  have pair := (rdo_pair H ip).2
  have digit := (ste_digits H ip).2
  have one : rdoV q m a 1=1 := by
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    omega
  have cut := (ste_cut (by decide : 0≤1) ip H).2
  rw [one] at cut
  have low := ste_low H (by omega : 0<a)
  rw [add_zero,pow_zero,one_mul,←cut] at low
  have eq : (d-1)/2^(m-(a+1))=steBase d u a t := by simpa using low
  have dv : 2^9∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 9≤a+2-t)) _
  exact ⟨one,eq,ursinia_eleven H.bad eq dv⟩

theorem ste_avoid (H : RdoRun e d u g m t f x q a) (ip : i<a) (pp : p.Prime)
    (oddp : p≠2) (small : p≤41) (dv : p∣steBase d u a t) : ¬p∣rdoV q m a i+1 := by
  have height := (nym_data H.bad H.main).1
  have no := saffron_avoid H.bad pp oddp (by omega : p<2^bayHeight d-1) (m-(a+i+1))
  rw [ste_low H ip,add_assoc] at no
  exact fun hit => no (dvd_add (dvd_mul_of_dvd_right dv _) hit)

#print axioms ste_cut
#print axioms ste_low
#print axioms ste_digits
#print axioms ste_one
#print axioms ste_avoid

end FiveSeedForest
