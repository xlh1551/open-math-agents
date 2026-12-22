import EustomaMultiple

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eust_gap (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (ev : bayWidth d%2=0) :
    let u := 2*bayWidth d-e
    (e%4=1 ∧ 3≤u ∧ u+26≤Nat.log 2 e) ∨ (e%4=3 ∧ 1≤u ∧ u+30≤Nat.log 2 e) := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have oe : padicValNat 2 n%6=1 := D.residue
  obtain ⟨_,a,b⟩ := endive_width D free fail upper
  intro u
  unfold u
  rcases (show padicValNat 2 n%4=1 ∨ padicValNat 2 n%4=3 by omega) with r|r
  · have := a r
    omega
  have := b r
  omega

theorem eust_limit {R : ℤ} (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (ev : bayWidth d%2=0) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    let u := 2*bayWidth d-e
    (16:ℤ)*e<2^u+(1-2^((u+1)/2)*R)^2 := by
  intro u
  obtain ⟨f,x,m,q,c,H,_,line,_,_,cp⟩ := eust_multiple bad upper ev res
  have qp := H.high.oq
  have val : (e:ℤ)*16≤(e:ℤ)*c := by exact_mod_cast Nat.mul_le_mul_left e cp
  rw [line]
  linarith only [val,show (0:ℤ)<q by omega]

theorem eust_scale {R : ℤ} (ht : 2*t=u+1) (le : L≤2^t)
    (sm : |R|≤M) :
    (L:ℤ)^2*(2^u+(1-2^t*R)^2)≤2^u*((L:ℤ)^2+2*(L*M+1)^2) := by
  have hp : (0:ℤ)≤L := by omega
  have ap : (0:ℤ)≤(2:ℤ)^t := by positivity
  have lp : (L:ℤ)≤2^t := by exact_mod_cast le
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp sm).1 (mul_nonneg ap hp)
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp sm).2 (mul_nonneg ap hp)
  have bound : |(L:ℤ)*(1-2^t*R)|≤2^t*((L:ℤ)*M+1) := by
    apply abs_le.mpr
    constructor <;> linarith only [hp,lp,ap,lo,hi]
  have pw : ((2:ℤ)^t)^2=2*(2:ℤ)^u := by
    rw [←pow_mul,mul_comm t,ht,pow_succ']
  have main := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs,mul_pow,mul_pow (2^t:ℤ),pw] at main
  linarith only [main]

#print axioms eust_gap
#print axioms eust_limit
#print axioms eust_scale

end FiveSeedForest
