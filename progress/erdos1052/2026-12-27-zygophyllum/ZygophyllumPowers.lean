import ZygophyllumNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zph_shift (op : Odd p) (gap : r+1=m*(p-1)) : m*p=r+m+1 := by
  have eq : m*(p-1)+m=m*p := by rw [←Nat.mul_succ,show (p-1).succ=p by have := op.pos;omega]
  omega

theorem zph_left (pp : p.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (fac : e=p*r) (gap : r+1=m*(p-1)) : 2*2^(e/2) ≡ 1 [MOD p] := by
  have ro := Nat.odd_iff.mp orr
  have mo := Nat.odd_iff.mp om
  have er := vls_split op fac gap
  have shift : e/2+1=p/2*(r+m) := by omega
  rw [←pow_succ',shift]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [pow_mul]
  exact sld_even_power pp op (by omega)

theorem zph_right (rp : r.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (fac : e=p*r) (gap : r+1=m*(p-1)) : (2^(e/2))^m ≡ 2 [MOD r] := by
  have odd : Odd e := fac.symm ▸ op.mul orr
  have eo := Nat.odd_iff.mp odd
  have ro := Nat.odd_iff.mp orr
  have mp := Nat.odd_iff.mp (om.mul op)
  have shift : e/2*m=(r/2)*(m*p+1)+1 := by
    have one := congrArg (· * m) (show e/2*2+1=e by omega)
    have two := congrArg (· * (m*p+1)) (show r/2*2+1=r by omega)
    have three := zph_shift op gap
    rw [fac] at one ⊢
    nlinarith only [one,two,three]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [←pow_mul,shift,pow_succ,pow_mul,sld_even_power rp orr (show (m*p+1)%2=0 by omega),one_mul]

theorem zph_signed (left : 2*x ≡ 1 [MOD p])
    (md : q+2*H*x ≡ 1+B+2*C*x^2 [MOD p]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ 2*q+2*H+p*b=2*(1+B)+C+p*a := by
  have hit := md.mul_left 2
  rw [show 2*(q+2*H*x)=2*q+2*H*(2*x) by ring,
    show 2*(1+B+2*C*x^2)=2*(1+B)+C*(2*x)^2 by ring] at hit
  have lhs := left.mul_left (2*H)
  have rhs := (left.pow 2).mul_left C
  rw [mul_one] at lhs
  rw [one_pow,mul_one] at rhs
  exact prt_signed (((lhs.symm.add_left _).trans hit).trans (rhs.add_left _))

#print axioms zph_shift
#print axioms zph_left
#print axioms zph_right
#print axioms zph_signed

end FiveSeedForest
