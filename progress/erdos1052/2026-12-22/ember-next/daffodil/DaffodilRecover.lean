import DaffodilSelect

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_recover (H : DaffodilData j u l f D R q B k) (large : 4*f+3<l)
    (P : ℕ) (even : P%2=0) (cap : P<2^l) :
    ∃S U : ℕ,S+2^(l+1)*U=2^(l+1)*P ∧ S≤R*P ∧
      xyrisBits (R*P-S)≤xyrisBits R*xyrisBits P ∧
      Nat.log 2 P≤(f+3)*xyrisBits P+2*xyrisBits U := by
  induction P using Nat.strong_induction_on with
  | h P ih =>
    by_cases nil : P=0
    · exact ⟨0,0,by simp [nil],Nat.zero_le _,by simp [nil,xyris_zero],by simp [nil]⟩
    let b := Nat.log 2 P
    let m := P-2^b
    let a := Nat.log 2 m
    have low : 2^b≤P := Nat.pow_log_le_self 2 nil
    have high : P<2^(b+1) := Nat.lt_pow_succ_log_self (by decide) _
    have bp : 0<b := by
      by_contra! no
      rw [show b=0 by omega] at high
      omega
    have bl : b<l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (low.trans_lt cap)
    have sm : m<2^b := by unfold m;rw [pow_succ] at high;omega
    have ab : a<b := by
      by_cases z : m=0
      · simpa [a,z] using bp
      exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        ((Nat.pow_log_le_self 2 z).trans_lt sm)
    have odd := dvd_pow_self 2 bp.ne'
    have me : m%2=0 := by unfold m;omega
    have mp := sm.trans_le low
    obtain ⟨S,U,eq,le,wt,lg⟩ := ih m mp me (mp.trans cap)
    obtain ⟨L,V,id,ll,ww,dv,bd⟩ := daffodil_piece H large ab bl.le
    have up : U≤m := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^(l+1))
      omega
    have uc : U<2^(a+1) := up.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
    have add : xyrisBits (V+U)=xyrisBits V+xyrisBits U := by
      obtain ⟨w,rfl⟩ := dv
      rw [aralia_join _ uc,xyris_pow]
    have sum : P=m+2^b := by unfold m;omega
    have bits : xyrisBits P=xyrisBits m+1 := aralia_bit low high
    refine ⟨S+L,V+U,?_,?_,?_,?_⟩
    · rw [mul_add,sum,mul_add];omega
    · rw [sum,mul_add];omega
    · have eq' : R*P-(S+L)=(R*m-S)+(R*2^b-L) := by rw [sum,mul_add];omega
      rw [eq',bits,mul_add,mul_one]
      exact (xyris_add _ _).trans (Nat.add_le_add wt ww)
    · rw [bits,mul_add,mul_one,add]
      change b≤_
      change a≤_ at lg
      omega

#print axioms daffodil_recover

end FiveSeedForest
