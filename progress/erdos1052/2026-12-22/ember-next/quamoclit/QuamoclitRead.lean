import QuamoclitBracket

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q W : ℕ}

theorem qm_scaled (wp : 0<W) (scale : A^2*R^2*q=4*Q*U*W)
    (lt : (A*t)^2<k^2*(4*Q*U)) (gt : k^2*(4*Q*U)<(A*(t+1))^2) :
    t^2*W<(R*k)^2*q ∧ (R*k)^2*q<(t+1)^2*W := by
  have eq := congrArg (k^2*·) scale
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=A^2)
    nlinarith only [eq,Nat.mul_lt_mul_of_pos_right lt wp]
  apply Nat.lt_of_mul_lt_mul_left (a:=A^2)
  nlinarith only [eq,Nat.mul_lt_mul_of_pos_right gt wp]

theorem qm_read (D : Waterlily d j h m q) (ap : 0<A) (lp : 1≤L)
    (time : v+L≤2*m+3) (scale : A^2*(2^v)^2*q=4*Q*U*2^(m-2))
    (ne : Q≠U) (near : 2^L*(elmDistance Q U)^2<2*(Q+U)) :
    ∃ V, V+(Q+U)=A*2^h*2^v ∧ (d-1)/2^(j-h-(v+L))=2^L*V/A := by
  let B := 2^L*(Q+U)
  let t := (B-1)/A
  have kp : 2≤2^L := Nat.pow_le_pow_right (by decide : 0<2) lp
  have zp : 0<elmDistance Q U := by unfold elmDistance;omega
  have bp : 0<B := by
    unfold B
    have : 0<Q+U := by omega
    positivity
  have lo : A*t<B := by
    have h := Nat.mul_div_le (B-1) A
    unfold t;omega
  have hi : B≤A*(t+1) := by
    have le : (B-1)/A<t+1 := Nat.lt_succ_self t
    rw [Nat.div_lt_iff_lt_mul ap,mul_comm] at le
    omega
  obtain ⟨left,right⟩ := qm_bracket kp zp (qm_dist Q U) near lo hi
  obtain ⟨l,r⟩ := qm_scaled (by positivity) scale left right
  rw [←pow_add] at l r
  have cut := D.read _ _ time l r
  let P := (d-1)/2^(j-h-(v+L))
  have id : A*P+A*(t+1)=2^L*(A*2^h*2^v) := by
    rw [←mul_add,←add_assoc,show P+t+1=2^h*2^(v+L) from cut,pow_add]
    ring
  have le : Q+U≤A*2^h*2^v := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^L by positivity)
    change B≤_
    omega
  let V := A*2^h*2^v-(Q+U)
  have val : V+(Q+U)=A*2^h*2^v := Nat.sub_add_cancel le
  have sum : 2^L*V+B=2^L*(A*2^h*2^v) := by unfold B;rw [←mul_add,val]
  rw [mul_add,mul_one] at id hi
  refine ⟨V,val,?_⟩
  change P=_
  have low : P≤2^L*V/A := by rw [Nat.le_div_iff_mul_le ap,mul_comm];omega
  have high : 2^L*V/A<P+1 := by rw [Nat.div_lt_iff_lt_mul ap,mul_comm (P+1) A,mul_add,mul_one];omega
  omega

#print axioms qm_scaled
#print axioms qm_read

end FiveSeedForest
