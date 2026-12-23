import RuelliaBeyond

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem rll_value {C S : ℕ → ℕ} (h : Rll C S l) (lp : 1≤l) (cn : B=C l+1) :
    2^l*(S l+2)=B^2 ∧ B≤2^l ∧ 2^l+1≤2*B ∧ (B%15=2 ∨ B%15=4) ∧ S l%15=0 := by
  obtain ⟨sq,cls⟩ := rll_classify h lp
  rw [←cn] at sq
  have ph := rll_pow l
  have md : 2^l%15*((S l+2)%15)%15=B%15*(B%15)%15 := by
    rw [←Nat.mul_mod,←Nat.mul_mod,sq,pow_two]
  refine ⟨sq,?_⟩
  rcases cls with ⟨ls,eq⟩|⟨ls,r,r5,rp,rl,eq⟩
  · have one : 2^l%15=2 := by omega
    have two : B%15=2 := by omega
    rw [one,two] at md
    omega
  obtain ⟨pos,big,res,_⟩ := rll_ratio r5 (show r≤l by omega) rp rfl rfl
  have one : 2^l%15=8 := by omega
  have two : B%15=4 := by omega
  rw [one,two] at md
  omega

theorem rll_defect (top : c+(p+1)=2^(m+1)) (line : q+c=2^m+s+1)
    (power : 2^(m+2)=W^2*N) (sq : N*(s+2)=B^2) (gap : c+1+Y=W*B) :
    p^2+Y*(2*(c+1)+Y)=2^(m+2)*q := by
  have small : (c+1)^2+Y*(2*(c+1)+Y)=2^(m+2)*(s+2) := by
    rw [power,mul_assoc,sq,←mul_pow,←gap]
    ring
  have plus : p^2+2^(m+2)*(c+1)=2^(m+2)*2^m+(c+1)^2 := by
    rw [show 2^(m+2)=(2:ℕ)^m*4 by rw [pow_add];norm_num]
    rw [pow_succ] at top
    have z : 2^m*2=p+(c+1) := by omega
    nlinarith only [congrArg (· ^ 2) z,congrArg (· * (c+1)) z]
  have pay := congrArg (2^(m+2)*·) line
  rw [mul_add,mul_add,mul_add,mul_one] at pay
  rw [mul_add (2^(m+2))] at small plus
  omega

theorem rll_limits (gap : c+1+Y=W*B) (value : T=2*(c+1)+Y)
    (power : U=W^2*N) (pval : 2*p+2=U-2*c) (large : 2*c≤U)
    (size : B≤N) (weight : N+1≤2*B) (small : Y<W)
    (lo : W≤z*Y) (hi : z*(Y+1)≤2*W) (zp : 4≤z) :
    2*p+2≤z*Y*T ∧ z*Y*T≤8*p := by
  have cap : W*N≤T := by nlinarith only [gap,value,small,Nat.mul_le_mul_left W weight]
  have up : T≤2*W*B := by nlinarith only [gap,value,Nat.zero_le Y]
  have low := Nat.mul_le_mul lo cap
  have upper := Nat.mul_le_mul_right (2*W*B) hi
  have lifted := Nat.mul_le_mul_left (z*Y) up
  have big := Nat.mul_le_mul_right (2*W*B) zp
  have base := Nat.mul_le_mul_left (W^2) size
  have add : 2*p+2+2*c=U := by omega
  constructor
  · nlinarith only [add,low,power,Nat.zero_le c]
  · nlinarith only [add,upper,lifted,big,base,gap,power,Nat.zero_le Y]

theorem rll_compare (sq : p^2+Y*T=U*q) (zp : 4≤z)
    (lo : 2*p+2≤z*Y*T) (hi : z*Y*T≤8*p) :
    (z*p+1)^2<z^2*U*q ∧ z^2*U*q<(z*p+4)^2 := by
  have id := congrArg (z^2*·) sq
  have l := Nat.mul_le_mul_left z lo
  have h := Nat.mul_le_mul_left z hi
  constructor <;> nlinarith only [id,l,h,zp]

#print axioms rll_value
#print axioms rll_defect
#print axioms rll_limits
#print axioms rll_compare

end FiveSeedForest
