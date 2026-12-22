import WintergreenSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_raw {W : ℕ} (H : DaffodilData j u l f D R q B k)
    (legal : Ivy (R-1)) (cost : 6≤f) (bad : PoppyBad e d) (hit : d-1=R-1+2^l*W) :
    let r := xyrisBits R
    8*l+30≤4*r^2+(f+50)*r+35*f := by
  intro r
  have rp : 1≤r := by unfold r;rw [aralia_odd H.odd];omega
  by_cases tiny : l≤4*f+3
  · nlinarith only [tiny,cost,rp,Nat.mul_le_mul_left f rp]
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
  have pl : 2^a≤P := by unfold P;omega
  have al : a≤Nat.log 2 P := Nat.le_log_of_pow_le (by decide) pl
  have val : P=(R-1)%2^M := by
    have div : 2^M*(R/2^M)+T=R := Nat.div_add_mod _ _
    have cap : T<2^M := Nat.mod_lt _ (by positivity)
    have eq : R-1=P+2^M*(R/2^M) := by unfold P;omega
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold P;omega)]
  obtain ⟨S,V,eq,le,prod,lg⟩ := winter_square H large legal cost bad hit
    (by unfold M;omega : M+3≤l) val
  have wt := daffodil_extract H large split pv S le eq
  have r1 := Nat.sub_add_cancel rp
  change 4*xyrisBits (R^2-S)≤4*r+(r+6)*(r-1) at prod
  change 8*Nat.log 2 P+16≤16*xyrisBits V+(f+14)*(r-1)+4*f at lg
  nlinarith only [prod,lg,wt,low,al,r1,congrArg (fun t : ℕ => t*r) r1,congrArg (fun t : ℕ => t*f) r1]

#print axioms winter_raw

end FiveSeedForest
