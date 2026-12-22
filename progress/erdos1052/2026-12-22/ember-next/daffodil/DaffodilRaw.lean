import DaffodilCopy

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_weight (H : DaffodilData j u l f D R q B k) (large : 4*f+3<l)
    (split : j=u+(l+1+M)) (pval : P+1=R%2^M) (even : P%2=0) :
    Nat.log 2 P≤(f+3)*xyrisBits R+2*((xyrisBits R)^2+f) := by
  have pc : P+1<2^M := by rw [pval];exact Nat.mod_lt _ (by positivity)
  have pl : P<2^l := lt_of_lt_of_le (by omega : P<2^M)
    (Nat.pow_le_pow_right (by decide : 0<2) (by have := H.width;omega))
  have pr : P≤R := by have := Nat.mod_le R (2^M);omega
  have id : 2^M*(R/2^M)+(P+1)=R := by rw [pval,Nat.div_add_mod]
  have sum : xyrisBits (R-P)+xyrisBits P=xyrisBits R := by
    have all := aralia_join (R/2^M) pc
    rw [id,aralia_odd (show (P+1)%2=1 by omega),Nat.add_sub_cancel] at all
    rw [show R-P=2^M*(R/2^M)+1 by omega,aralia_join _ (show 1<2^M by omega),
      show xyrisBits 1=1 from aralia_one 0]
    omega
  obtain ⟨S,U,eq,le,prod,lg⟩ := daffodil_recover H large P even pl
  have square := le.trans (show R*P≤R^2 by rw [sq];exact Nat.mul_le_mul_left _ pr)
  have lo := daffodil_extract H large split pval S square eq
  have hi : xyrisBits (R^2-S)≤(xyrisBits R)^2 := by
    have parts : R^2-S=R*(R-P)+(R*P-S) := by
      rw [sq,Nat.mul_sub]
      have := Nat.mul_le_mul_left R pr
      rw [sq] at square
      omega
    rw [parts,sq]
    refine (xyris_add _ _).trans ((Nat.add_le_add (yarrow_product R (R-P)) prod).trans_eq ?_)
    rw [←mul_add,sum]
  exact lg.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (lo.trans (Nat.add_le_add_right hi f))))

theorem daffodil_raw (H : DaffodilData j u l f D R q B k) :
    l≤4*f+3+(f+3)*xyrisBits R+2*(xyrisBits R)^2 := by
  by_cases tiny : l≤4*f+3
  · omega
  have large : 4*f+3<l := by omega
  let M := l-f-1
  have split : j=u+(l+1+M) := by unfold M;have := H.width;omega
  have mp : 0<M := by unfold M;omega
  let T := R%2^M
  let a := Nat.log 2 T
  obtain ⟨odd,lo,_,_,bound⟩ := daffodil_tail H large mp (Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
  change l-a≤max (f+1) (2*(l-M)+1) at bound
  have low : l≤2*f+3+a := by unfold M at bound;omega
  have ap : 0<a := by omega
  have dv := dvd_pow_self 2 ap.ne'
  change T%2=1 at odd
  change 2^a≤T at lo
  let P := T-1
  have pv : P+1=R%2^M := by change P+1=T;unfold P;omega
  have ep : P%2=0 := by unfold P;omega
  have pl : 2^a≤P := by unfold P;omega
  have al : a≤Nat.log 2 P := Nat.le_log_of_pow_le (by decide) pl
  have := daffodil_weight H large split pv ep
  omega

#print axioms daffodil_weight
#print axioms daffodil_raw

end FiveSeedForest
