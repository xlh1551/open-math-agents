import BetulaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem btl_copy (R : BtlRun e d u g m t f x q a) (low : t≤k) (deep : k≤m)
    (narrow : k≤2*(t-1)+2) (eq : k=t-1+i)
    (top : jsnTop d (bayWidth d) (bayHeight d) (k-1)=2^(k-1)+r) :
    pavY d m k=2^i*((d-1)/2^u)+r := by
  have tp := R.tp
  have off := R.main.offset
  have ux := R.main.ux
  have line := spn_persist R.bad R.main R.head (by omega) (by omega) le_rfl low deep narrow
  have sum := pav_sum R.bad R.main (by omega : k-1≤m)
  rw [top,pow_succ'] at sum
  have two : 2^(k-1)=2*2^(k-2) := by rw [←pow_succ',show k-2+1=k-1 by omega]
  have bot : jsnBottom q m k=2^(k-2)+r := by omega
  have base := cms_shift R.main
  rw [R.low] at base
  have lift := congrArg (2^i*·) base
  rw [mul_add,mul_add,←pow_add 2 _ (t-3),show i+(t-3)=k-2 by omega] at lift
  have shift := nerine_shift R.main.main (show bayWidth d-x=m-k+i by omega)
  unfold jsnBottom at bot
  rw [bot] at shift
  unfold pavY
  omega

theorem btl_base (R : BtlRun e d u g m t f x q a) (ip : i≤a+2-t) :
    pavY d m (t-1+i)=2^i*((d-1)/2^u) := by
  have tp := R.tp
  have lb := R.lb
  have ub := R.ub
  have rm := R.room
  have sz := R.size
  by_cases zero : i=0
  · have off := R.main.offset
    rw [zero,pavY,add_zero,show m-(t-1)=u by omega,pow_zero,one_mul]
  exact btl_copy (k:=t-1+i) (i:=i) (r:=0) R (by omega) (by omega) (by omega) rfl
    (mlv_cut R.before (by omega) (by omega))

theorem btl_pair (R : BtlRun e d u g m t f x q a) (ip : i≤32) :
    pavY d m (a+1+i)=2^(a+2-t+i)*((d-1)/2^u)+rdoU d a i := by
  have tp := R.tp
  have lb := R.lb
  have ub := R.ub
  have rm := R.room
  apply btl_copy R (by omega) (by omega) (by omega) (by omega)
  rw [show a+1+i-1=a+i by omega]
  exact (btl_top R ip).1

theorem btl_next (R : BtlRun e d u g m t f x q a) (ip : i+4≤32)
    (cz : pavC d (a+i)%15=0) (yz : pavY d m (a+1+i)%15=0) :
    (pavC d (a+(i+4))=16*pavC d (a+i) ∧ pavY d m (a+1+(i+4))=16*pavY d m (a+1+i)+15) ∨
    (pavC d (a+(i+4))=16*pavC d (a+i)+15 ∧ pavY d m (a+1+(i+4))=16*pavY d m (a+1+i)) := by
  have tp := R.tp
  have lb := R.lb
  have ub := R.ub
  have rm := R.room
  have step := spn_block R.bad R.main R.head (by omega) (by omega) le_rfl
    (by omega : t≤a+1+i) (by omega) (by omega) (by rwa [show a+1+i-1=a+i by omega]) yz
  rw [show a+1+i-1=a+i by omega,show a+1+i+4-1=a+(i+4) by omega,add_assoc (a+1) i 4] at step
  exact step

theorem btl_zeros (R : BtlRun e d u g m t f x q a) (dv : 4∣i) (ip : i≤32) :
    pavC d (a+i)%15=0 ∧ pavY d m (a+1+i)%15=0 := by
  obtain ⟨z,rfl⟩ := dv
  induction z with
  | zero =>
    have rm := R.room
    have sum := pav_sum R.bad R.main (by omega : a≤m)
    rw [R.before,pow_succ'] at sum
    have cyc : 2^a%15=1 := by rw [nerine_cycle,Nat.mod_eq_zero_of_dvd R.dv];decide
    have lb := R.lb
    have tp := R.tp
    have base := btl_base R (le_refl (a+2-t))
    rw [show t-1+(a+2-t)=a+1 by omega] at base
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨by omega,?_⟩
    rw [base,Nat.mul_mod,R.residue,mul_zero,Nat.zero_mod]
  | succ z ih =>
    rw [Nat.mul_succ] at ip ⊢
    obtain ⟨cz,yz⟩ := ih (by omega)
    rcases btl_next R ip cz yz with ⟨lo,hi⟩|⟨lo,hi⟩ <;> omega

theorem btl_block (R : BtlRun e d u g m t f x q a) (dv : 4∣i) (ip : i+4≤32) :
    rdoU d a (i+4)=16*rdoU d a i ∨ rdoU d a (i+4)=16*rdoU d a i+15 := by
  obtain ⟨cz,yz⟩ := btl_zeros R dv (by omega)
  have low := btl_pair R (by omega : i≤32)
  have high := btl_pair R ip
  rw [←add_assoc (a+2-t) i 4,pow_add _ _ 4,show (2:ℕ)^4=16 by decide,
    mul_comm _ 16,mul_assoc 16] at high
  rcases btl_next R ip cz yz with ⟨_,one⟩|⟨_,zero⟩ <;> omega

theorem btl_first (R : BtlRun e d u g m t f x q a) : rdoU d a 4=15 := by
  have bit := btl_cut R (by decide : 1≤4) (by decide)
  have block := btl_block R (by decide : 4∣0) (by decide)
  have low : rdoU d a 0=0 := by rw [rdoU,add_zero,R.before,Nat.sub_self]
  have hit : rdoU d a 1=1 := by rw [rdoU,R.after];omega
  norm_num at bit block
  omega

#print axioms btl_copy
#print axioms btl_base
#print axioms btl_pair
#print axioms btl_next
#print axioms btl_zeros
#print axioms btl_block
#print axioms btl_first

end FiveSeedForest
