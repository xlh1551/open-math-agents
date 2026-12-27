import AbutilonNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_shift (op : Odd p) (gap : r+t=m*(p-1)) : m*p=r+m+t := by
  have eq : m*(p-1)+m=m*p := by
    rw [←Nat.mul_succ,show (p-1).succ=p by have := op.pos;omega]
  omega

theorem abt_square (tt : t+1=2*k) (dd : D=2^k) (mm : M=2^t) : D^2=2*M := by
  rw [dd,mm,←pow_mul,show k*2=t+1 by omega,pow_succ']

theorem abt_left (pp : p.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (fac : e=p*r) (gap : r+t=m*(p-1)) (tt : t+1=2*k) (dd : D=2^k) :
    D*2^(e/2) ≡ 1 [MOD p] := by
  have eo := Nat.odd_iff.mp (show Odd e from fac.symm ▸ op.mul orr)
  have ro := Nat.odd_iff.mp orr
  have mo := Nat.odd_iff.mp om
  have er := vls_split op fac gap
  have shift : k+e/2=p/2*(r+m) := by omega
  rw [dd,←pow_add,shift]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [pow_mul]
  exact sld_even_power pp op (by omega)

theorem abt_right (rp : r.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (fac : e=p*r) (gap : r+t=m*(p-1)) (tt : t+1=2*k) (dd : D=2^k) :
    (2^(e/2))^m ≡ D [MOD r] := by
  have eo := Nat.odd_iff.mp (show Odd e from fac.symm ▸ op.mul orr)
  have ro := Nat.odd_iff.mp orr
  have mp := Nat.odd_iff.mp (om.mul op)
  have shift : e/2*m=(r/2)*(m*p+1)+k := by
    have one := congrArg (· * m) (show e/2*2+1=e by omega)
    have two := congrArg (· * (m*p+1)) (show r/2*2+1=r by omega)
    have three := abt_shift op gap
    rw [fac] at one ⊢
    nlinarith only [one,two,three,tt]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [dd]
  push_cast
  rw [←pow_mul,shift,pow_add,pow_mul,sld_even_power rp orr (show (m*p+1)%2=0 by omega),one_mul]

theorem abt_signed (sq : D^2=2*M) (left : D*x ≡ 1 [MOD p])
    (md : q+2*H*x ≡ 1+B+2*C*x^2 [MOD p]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ M*q+D*H+p*b=M*(1+B)+C+p*a := by
  have low : M*(q+2*H*x)=M*q+D*H*(D*x) := by
    calc
      _ = M*q+(2*M)*H*x := by ring
      _ = _ := by rw [←sq];ring
  have high : M*(1+B+2*C*x^2)=M*(1+B)+C*(D*x)^2 := by
    calc
      _ = M*(1+B)+C*(2*M)*x^2 := by ring
      _ = _ := by rw [←sq];ring
  have hit := md.mul_left M
  rw [low,high] at hit
  have lhs := left.mul_left (D*H)
  have rhs := (left.pow 2).mul_left C
  rw [mul_one] at lhs
  rw [one_pow,mul_one] at rhs
  exact prt_signed (((lhs.symm.add_left _).trans hit).trans (rhs.add_left _))

#print axioms abt_shift
#print axioms abt_square
#print axioms abt_left
#print axioms abt_right
#print axioms abt_signed

end FiveSeedForest
