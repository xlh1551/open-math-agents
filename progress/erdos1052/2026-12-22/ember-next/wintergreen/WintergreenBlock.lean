import WintergreenClip

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_block {W : ℕ} (H : DaffodilData j u l f D R q B k)
    (large : 4*f+3<l) (legal : Ivy (R-1)) (cost : 6≤f)
    (bad : PoppyBad e d) (hit : d-1=R-1+2^l*W)
    (bits : R-1=P+2^b*(16*y+15)) (low : P<2^a)
    (pos : 1≤a) (ab : a≤b) (bl : b+4≤l) (cap : c≤7) :
    ∃L U : ℕ,L+2^(l+1)*U=2^(l+1)*(2^b*(2*c+1)) ∧ L≤15*R*2^b ∧
      xyrisBits (15*R*2^b-L)≤xyrisBits R+6 ∧ 2^a∣U ∧ U<2^(b+4) ∧
      2*(b+4)+winterCredit d (b+4) f≤2*a+4*xyrisBits U+(f+14)+winterCredit d a f := by
  obtain ⟨L,U,id,le,prod,dv,wt,span⟩ :=
    winter_piece H large legal (by omega : a-1<b) (by omega)
  rw [Nat.sub_add_cancel pos] at dv
  have ub : U≤2^b := Nat.le_of_mul_le_mul_left (by omega : 2^(l+1)*U≤2^(l+1)*2^b) (by positivity)
  have ul : U<2^(b+1) := by rw [pow_succ];have : 0<2^b := (by positivity);omega
  have add := aralia_join c ul
  have bit : d-1=P+2^b*(15+16*(y+2^(l-(b+4))*W)) := by
    have pw : 2^l=2^b*2^4*2^(l-(b+4)) := by
      rw [←pow_add,←pow_add,show b+4+(l-(b+4))=l by omega]
    rw [hit,bits,pw];ring
  have charge := winter_charge bad bit low cost wt (by omega)
  refine ⟨L,2^(b+1)*c+U,?_,?_,prod,dvd_add (dvd_mul_of_dvd_left
    (pow_dvd_pow 2 (by omega)) c) dv,?_,?_⟩
  · rw [mul_add,←add_assoc,add_right_comm,id,pow_succ];ring
  · exact le.trans (Nat.mul_le_mul_right _ (by omega))
  · have lt := Nat.mul_le_mul_left (2^b) cap
    rw [pow_succ,pow_add 2 b 4]
    norm_num
    nlinarith only [ub,lt,show 0<2^b by positivity]
  · rw [add];omega

#print axioms winter_block

end FiveSeedForest
