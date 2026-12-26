import CornusWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem crn_band (R : BtlRun e d u g m t f x q a) (deep : k+1≤m) (start : 1≤k) :
    (jsnTop d (bayWidth d) (bayHeight d) k)^2<2^(k+1)*(jsnBottom q m (k+1)+1) ∧
    2^(k+1)*jsnBottom q m (k+1)<(jsnTop d (bayWidth d) (bayHeight d) k+1)^2 := by
  have fit := deep.trans R.size
  have dep := R.main.deep
  obtain ⟨lo,hi⟩ := jsn_band R.main.band (by omega : 2≤k+1) fit deep (by omega)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) (k+1)=_) (rfl : jsnBottom q m (k+1)=_)
  obtain ⟨b,bb,bit⟩ := jsn_child (y:=2^bayWidth d-d) fit
  change jsnTop d (bayWidth d) (bayHeight d) (k+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) k+b at bit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  rw [pow_add 2 (k+1) 2] at lo hi
  have le : 2*jsnTop d (bayWidth d) (bayHeight d) k≤jsnTop d (bayWidth d) (bayHeight d) (k+1) :=
    by omega
  have ge : jsnTop d (bayWidth d) (bayHeight d) (k+1)+1≤2*(jsnTop d (bayWidth d) (bayHeight d) k+1) :=
    by omega
  constructor
  · nlinarith only [lo,Nat.pow_le_pow_left le 2]
  nlinarith only [hi,Nat.pow_le_pow_left ge 2]

theorem crn_squeeze (ap : 1≤A) (len : L≤A)
    (base : B+1=2*A^2+2*A) (sum : M=A^2+2*A)
    (down : L*B≤p) (up : n+1≤L*M) (band : p^2<4*A^2*L*(n+1)) :
    p=L*B ∧ n+1=L*M := by
  have sq : B^2+4*A=4*A^2*M+1 := by
    rw [sum]
    nlinarith only [base,congrArg (fun z : ℕ => z^2) base]
  have scale := congrArg (L^2*·) sq
  have cost : 4*A*L^2≤4*A^2*L := by
    nlinarith only [Nat.mul_le_mul_left (4*A*L) len]
  have add : 4*A^2*L≤2*(L*B) := by
    nlinarith only [Nat.mul_le_mul_left (2*L) (show 2*A^2≤B by omega)]
  have upper := band.trans_le (Nat.mul_le_mul_left (4*A^2*L) up)
  have eq : p=L*B := by
    by_contra! no
    have more : L*B+1≤p := by omega
    nlinarith only [Nat.pow_le_pow_left more 2,scale,cost,add,upper,Nat.zero_le (L^2)]
  refine ⟨eq,?_⟩
  by_contra! no
  have small : n+1+1≤L*M := by omega
  nlinarith only [Nat.mul_le_mul_left (4*A^2*L) small,scale,cost,band,
    Nat.pow_le_pow_left down 2,Nat.zero_le (L^2)]

theorem crn_origin (R : BtlRun e d u g m t f x q a) (deep : 2*a+2≤m) :
    jsnTop d (bayWidth d) (bayHeight d) (2*a+1)+1=2*(2^a)^2+2*2^a ∧
    jsnBottom q m (2*a+2)+1=(2^a)^2+2*2^a := by
  have fit : a+1+(a+1)≤m := by omega
  obtain ⟨top,_,bot⟩ := crn_repr R le_rfl fit
  have zero := crn_ones R le_rfl fit
  rw [zero,add_zero,show a+(a+1)=2*a+1 by omega,pow_succ'] at top
  rw [zero,add_zero,show a+1+(a+1)=2*a+2 by omega,show a+(a+1)-1=a*2 by omega,
    pow_mul,pow_succ' 2 a] at bot
  exact ⟨top.trans (by ring),bot⟩

theorem crn_square (R : BtlRun e d u g m t f x q a) (ip : i≤a) (deep : 2*a+2+i≤m) :
    jsnTop d (bayWidth d) (bayHeight d) (2*a+1+i)=2^i*(2*(2^a)^2+2*2^a-1) ∧
    jsnBottom q m (2*a+2+i)+1=2^i*((2^a)^2+2*2^a) := by
  have sz := R.size
  have pos : 0<(2:ℕ)^i := by positivity
  have ap : 1≤(2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  obtain ⟨top,bot⟩ := crn_origin R (by omega)
  have down := (nerine_floor (jsnTop d (bayWidth d) (bayHeight d) (2*a+1+i)) pos).1
  have up := (nerine_floor (jsnBottom q m (2*a+2+i)) pos).2
  have tc : jsnTop d (bayWidth d) (bayHeight d) (2*a+1+i)/2^i=
      jsnTop d (bayWidth d) (bayHeight d) (2*a+1) := by
    unfold jsnTop
    rw [Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-(2*a+1+i)+i=bayWidth d-bayHeight d-(2*a+1) by omega]
  have bc : jsnBottom q m (2*a+2+i)/2^i=jsnBottom q m (2*a+2) := by
    unfold jsnBottom
    rw [Nat.div_div_eq_div_mul,←pow_add,show m-(2*a+2+i)+i=m-(2*a+2) by omega]
  rw [tc,show jsnTop d (bayWidth d) (bayHeight d) (2*a+1)=2*(2^a)^2+2*2^a-1 by omega,
    mul_comm _ (2^i)] at down
  rw [bc,bot,mul_comm _ (2^i)] at up
  have band := (crn_band R (by omega : 2*a+1+i+1≤m) (by omega)).1
  have power : 2^(2*a+2+i)=4*(2^a)^2*2^i := by
    rw [show 2*a+2+i=2+a*2+i by omega,pow_add,pow_add,pow_mul]
    rfl
  rw [show 2*a+1+i+1=2*a+2+i by omega,power] at band
  exact crn_squeeze ap (Nat.pow_le_pow_right (by decide) ip)
    (by omega) rfl down up band

#print axioms crn_band
#print axioms crn_squeeze
#print axioms crn_origin
#print axioms crn_square

end FiveSeedForest
