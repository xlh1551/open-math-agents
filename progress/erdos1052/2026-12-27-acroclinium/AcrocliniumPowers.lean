import AcrocliniumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_shift (op : Odd p) (gap : r=m*(p-1)+t) : m*p+t=r+m := by
  have eq : m*(p-1)+m=m*p := by
    rw [←Nat.mul_succ,show (p-1).succ=p by have := op.pos;omega]
  omega

theorem acr_left (pp : p.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (fac : e=p*r) (gap : r=m*(p-1)+t) (tt : t=2*k+1) (dd : D=2^k) :
    2^(e/2) ≡ D [MOD p] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp orr
  have mo := Nat.odd_iff.mp om
  have shift : e/2=(p/2)*(r+m)+k := by
    have mul := congrArg (· * m) (show p/2*2+1=p by omega)
    rw [add_mul,one_mul,mul_comm p m,mul_right_comm (p/2) 2 m] at mul
    rw [hlsPrior_kalmia_half op orr fac,mul_add]
    have eq := acr_shift op gap
    omega
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [dd]
  push_cast
  rw [shift,pow_add,pow_mul,sld_even_power pp op (show (r+m)%2=0 by omega),one_mul]

theorem acr_right (rp : r.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (fac : e=p*r) (gap : r=m*(p-1)+t) (tt : t=2*k+1) (dd : D=2^k) :
    D*(2^(e/2))^m ≡ 1 [MOD r] := by
  have eo := Nat.odd_iff.mp (show Odd e from fac.symm ▸ op.mul orr)
  have ro := Nat.odd_iff.mp orr
  have mp := Nat.odd_iff.mp (om.mul op)
  have shift : k+e/2*m=(r/2)*(m*p+1) := by
    have one := congrArg (· * m) (show e/2*2+1=e by omega)
    have two := congrArg (· * (m*p+1)) (show r/2*2+1=r by omega)
    have three := acr_shift op gap
    rw [fac] at one ⊢
    nlinarith only [one,two,three,tt]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [dd]
  push_cast
  rw [←pow_mul,←pow_add,shift,pow_mul]
  exact sld_even_power rp orr (by omega)

theorem acr_signed (op : Odd p) (eq8 : q ≡ 1+B [MOD 8]) (left : x ≡ D [MOD p])
    (md : q+2*H*x ≡ 1+B+2*C*x^2 [MOD p]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ q+2*H*D+2*p*b=1+B+2*C*D^2+2*p*a := by
  have one := ((left.symm.mul_left (2*H)).add_left q).trans
    (md.trans (((left.pow 2).mul_left (2*C)).add_left (1+B)))
  have even : q ≡ 1+B [MOD 2] := eq8.of_dvd (by decide)
  have hl : 2*H*D ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr ⟨H*D,mul_assoc _ _ _⟩
  have hr : 2*C*D^2 ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr ⟨C*D^2,mul_assoc _ _ _⟩
  have parity : q+2*H*D ≡ 1+B+2*C*D^2 [MOD 2] := by
    simpa only [add_zero] using (hl.add_left q).trans (even.trans (hr.add_left (1+B)).symm)
  exact prt_signed ((Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr op)).mp ⟨parity,one⟩)

#print axioms acr_shift
#print axioms acr_left
#print axioms acr_right
#print axioms acr_signed

end FiveSeedForest
