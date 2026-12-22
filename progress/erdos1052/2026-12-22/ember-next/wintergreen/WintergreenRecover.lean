import WintergreenBlock

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_recover {W : ℕ} (H : DaffodilData j u l f D R q B k)
    (large : 4*f+3<l) (legal : Ivy (R-1)) (cost : 6≤f)
    (bad : PoppyBad e d) (hit : d-1=R-1+2^l*W)
    (room : M+3≤l) (ok : Ivy y)
    (bits : R-1=P+2^b*y) (low : P<2^a) (pos : 1≤a) (ab : a≤b) :
    ∃S V : ℕ,S+2^(l+1)*V=2^(l+1)*((2^b*y)%2^M) ∧ S≤R*(2^b*y) ∧ 2^a∣V ∧
      4*xyrisBits (R*(2^b*y)-S)≤(xyrisBits R+6)*xyrisBits y ∧
      8*Nat.log 2 ((2^b*y)%2^M)≤8*a+16*xyrisBits V+(f+14)*xyrisBits y+4*winterCredit d a f := by
  induction ok generalizing P a b with
  | zero => exact ⟨0,0,by simp,by simp,dvd_zero _,by simp [xyris_zero],by simp⟩
  | @even y ok ih =>
    have eq : 2^b*(2*y)=2^(b+1)*y := by rw [pow_succ,mul_assoc]
    rw [eq] at bits
    rw [eq,xyris_even]
    exact ih bits low pos (by omega)
  | @ones y ok ih =>
    by_cases over : M≤b
    · have zero := Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left (pow_dvd_pow 2 over) (16*y+15))
      refine ⟨0,0,by simp [zero],by simp,dvd_zero _,?_,by simp [zero]⟩
      rw [Nat.sub_zero,mul_left_comm R,xyris_pow]
      exact (winter_product legal H.odd (Ivy.ones ok)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have sm : P+2^b*15<2^(b+4) := by
      have := low.trans_le (Nat.pow_le_pow_right (by decide) ab)
      rw [pow_add]
      norm_num
      omega
    have id : R-1=P+2^b*15+2^(b+4)*y := by rw [bits,pow_add];ring
    obtain ⟨S,V,eq,le,dv,wt,lg⟩ := ih id sm (by omega) (le_refl _)
    obtain ⟨c,cap,clip,hi⟩ := winter_clip b M y (by omega)
    obtain ⟨L,U,piece,ll,prod,du,uc,charge⟩ :=
      winter_block H large legal cost bad hit bits low pos ab (by omega) cap
    have upper : 2^b*(2*c+1)<2^(b+4) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by norm_num;omega) (by positivity)
    have add := winter_weight_sum uc dv
    have log := winter_log upper hi
    have mul : R*(2^b*(16*y+15))=R*(2^(b+4)*y)+15*R*2^b := by rw [pow_add];ring
    refine ⟨S+L,V+U,?_,?_,dvd_add ((pow_dvd_pow 2 (show a≤b+4 by omega)).trans dv) du,?_,?_⟩
    · rw [clip,mul_add,mul_add];omega
    · rw [mul];omega
    · have split : R*(2^b*(16*y+15))-(S+L)=(R*(2^(b+4)*y)-S)+(15*R*2^b-L) := by
        rw [mul];omega
      rw [split,winter_four,mul_add (xyrisBits R+6)]
      have := xyris_add (R*(2^(b+4)*y)-S) (15*R*2^b-L)
      omega
    · rw [clip,add,winter_four,mul_add (f+14)]
      omega

#print axioms winter_recover

end FiveSeedForest
