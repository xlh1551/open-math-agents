import AraliaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aralia_fields (H : PeonyLower e d j h u q)
    (small : 2*q≤2^u) (near : (2^j-d)*2^h≤2*2^j) (odd : d%2=1)
    (range : YarrowRange e j h u s) (jl : l=j-h+1) :
    AraliaData j u l (u+2*l-j) (2^j-d) (2^l-(2^j-d)) q := by
  have lt := H.below
  have cap := yarrow_limit H near
  rw [←jl] at cap
  have high := H.high
  have ha := H.ha
  have low := range.low
  have ht := range.height
  have split := H.split
  have dv := dvd_pow_self 2 (show j≠0 by omega)
  have dl := dvd_pow_self 2 (show l≠0 by omega)
  refine ⟨?_,by omega,by omega,by omega,by omega,small,by omega⟩
  have link := congrArg (fun x : ℕ => q*x) (show 2^j-d+d=2^j by omega)
  nlinarith only [H.first,link]

theorem aralia_complement (H : AraliaData j u l f (2^j-d) R q)
    (lj : l≤j) (lt : d<2^j) (count : xyrisBits (d-1)+N=j) :
    N+xyrisBits R=l+1 := by
  have comp := H.comp
  have pos := H.pos
  have odd := H.odd
  have mul : 2^l*2^(j-l)=2^j := by rw [←pow_add,Nat.add_sub_of_le lj]
  have form : d-1=2^l*(2^(j-l)-1)+(R-1) := by
    rw [Nat.mul_sub,mul,mul_one]
    have := Nat.pow_le_pow_right (by decide : 0<2) lj
    omega
  rw [form,aralia_join _ (show R-1<2^l by omega),aralia_ones] at count
  have := aralia_odd odd
  omega

#print axioms aralia_fields
#print axioms aralia_complement

end FiveSeedForest
