import ZantedeschiaTotal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ab_size (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d) (size : R=yaSpan e d p)
    (low : p≤Nat.log 2 e) (val : g=e+4-4*bayHeight d) :
    524599≤e ∧ 3≤g ∧ g≤Nat.log 2 e-12 ∧ 4*e≤17*L ∧ 9*R^2<16*e*g := by
  obtain ⟨n,F,data,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have big : 524599≤E := by
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise data free small)
  obtain ⟨_,_,quad,gap,late,_⟩ := (iris_candidate data free).resolve_left (Nat.not_le.mpr fail)
  have near := late (by change 524288≤E;omega)
  have high := fern_candidate data free
  have gp : 3≤E+4-4*bayHeight d := by unfold E;omega
  have length : E≤4*L+2*elmDistance E (2*bayWidth d)+1 := by
    unfold E elmDistance
    omega
  have cap := xer_span big rfl gp near quad (H:=xerSpan E d (Nat.log 2 E)) rfl le_rfl
  have lt : R≤2*xerSpan E d (Nat.log 2 E) := by
    unfold yaSpan at size
    unfold xerSpan E
    omega
  refine ⟨big,by omega,by omega,?_,?_⟩
  · unfold E at *
    omega
  rw [val]
  change 9*R^2<16*E*(E+4-4*bayHeight d)
  nlinarith only [cap,Nat.pow_le_pow_left lt 2]

theorem ab_log (big : 524599≤e) (wide : 4*e≤17*L) (cap : 9*R^2<16*e*g)
    (small : L<b*R*4^A) (fac : 17^2*b^2<9*2^h) :
    Nat.log 2 e≤h+Nat.log 2 g+4*A := by
  have lt : e<2^h*g*2^(4*A) := by
    have low := Nat.pow_le_pow_left (wide.trans (Nat.mul_le_mul_left 17 small.le)) 2
    have power : (4^A)^2=2^(4*A) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,show 2*(A*2)=2^2*A by omega]
    simp only [mul_pow,power] at low
    have aux := Nat.mul_lt_mul_of_pos_left cap
      (show 0<17^2*b^2*2^(4*A) by
        have : 0<b := by by_contra! no;rw [show b=0 by omega,zero_mul,zero_mul] at small;omega
        positivity)
    have aux' := Nat.mul_le_mul_right (16*e*g*2^(4*A)) fac.le
    suffices result : e*(144*e)<2^h*g*2^(4*A)*(144*e) from Nat.lt_of_mul_lt_mul_right result
    nlinarith only [low,aux,aux']
  have next : g<2^(Nat.log 2 g+1) := Nat.lt_pow_succ_log_self (by decide) _
  have top := lt.trans (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left next (by positivity)) (by positivity))
  rw [←pow_add,←pow_add] at top
  have := Nat.log_lt_of_lt_pow (by omega : e≠0) top
  omega

#print axioms ab_size
#print axioms ab_log

end FiveSeedForest
