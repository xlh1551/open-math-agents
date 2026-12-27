import RudbeckiaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y Z a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sld_even_power (pp : p.Prime) (op : Odd p) (even : v%2=0) :
    ((2:ZMod p)^(p/2))^v=1 := by
  rw [show v=2*(v/2) by omega,pow_mul]
  rcases qsn_euler pp op with pos|neg
  · rw [pos,one_pow,one_pow]
  rw [neg,neg_sq,one_pow,one_pow]

theorem sld_left (pp : p.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (fac : e=p*r) (gap : r=m*p+g) (hs : h+1=m+g) (tt : T=2^(h/2)) :
    2^(e/2) ≡ T [MOD p] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp orr
  have mo := Nat.odd_iff.mp om
  have shift : e/2=(p/2)*(r+m)+h/2 := by
    have mul := congrArg (· * m) (show p/2*2+1=p by omega)
    rw [add_mul,one_mul,mul_comm p m,mul_right_comm (p/2) 2 m] at mul
    rw [hlsPrior_kalmia_half op orr fac,mul_add]
    omega
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [tt]
  push_cast
  rw [shift,pow_add,pow_mul,sld_even_power pp op (show (r+m)%2=0 by omega),one_mul]

theorem sld_right (rp : r.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (odd : Odd e) (fac : e=p*r) (gap : r=m*p+g) (hs : h+1=m+g)
    (tt : T=2^(h/2)) : T*(2^(e/2))^m ≡ 1 [MOD r] := by
  have eo := Nat.odd_iff.mp odd
  have ro := Nat.odd_iff.mp orr
  have mp := Nat.odd_iff.mp (om.mul op)
  have mo := Nat.odd_iff.mp om
  have shift : h/2+e/2*m=(r/2)*(m*p+1) := by
    have one := congrArg (· * m) (show e/2*2+1=e by omega)
    have two := congrArg (· * (m*p+1)) (show r/2*2+1=r by omega)
    have hh : h/2*2+1=m+g := by omega
    rw [fac] at one ⊢
    nlinarith only [one,two,hh,gap]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [tt]
  push_cast
  rw [←pow_mul,←pow_add,shift,pow_mul]
  exact sld_even_power rp orr (by omega)

theorem sld_signed (op : Odd p) (even : 2∣T) (four : 4∣2*H)
    (eight : q ≡ 1+B [MOD 8]) (left : x ≡ T [MOD p])
    (md : q+2*H*x ≡ 1+B+2*C*x^2 [MOD p]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ q+2*H*T+8*p*b=1+B+2*C*T^2+8*p*a := by
  have one := ((left.symm.mul_left (2*H)).add_left q).trans
    (md.trans (((left.pow 2).mul_left (2*C)).add_left (1+B)))
  simpa only [add_zero] using qsn_crt (C:=C) (E:=2*H*T) (F:=0) op even four eight
    (Or.inl ⟨rfl,rfl⟩) (by rwa [add_zero])

#print axioms sld_even_power
#print axioms sld_left
#print axioms sld_right
#print axioms sld_signed

end FiveSeedForest
