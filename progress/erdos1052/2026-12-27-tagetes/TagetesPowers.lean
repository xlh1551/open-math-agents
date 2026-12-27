import TagetesBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tgt_left (pp : p.Prime) (op : Odd p) (orr : Odd r)
    (em : Even m) (fac : e=p*r) (gap : r=m*p+g) (hs : h+1=m+g) (tt : T=2^(h/2))
    (md : q+V*2^(e/2) ≡ 1+B+2*C*(2^(e/2))^2 [MOD p]) :
    ∃ E F : ℕ, ((E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T)) ∧
      q+E ≡ 1+B+2*C*T^2+F [MOD p] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp orr
  have mo := Nat.even_iff.mp em
  have ob : Odd (r+m) := Nat.odd_iff.mpr (by omega)
  have shift : e/2=(p/2)*(r+m)+h/2 := by
    have mul := congrArg (· * m) (show p/2*2+1=p by omega)
    rw [add_mul,one_mul,mul_comm p m,mul_right_comm (p/2) 2 m] at mul
    rw [hlsPrior_kalmia_half op orr fac,mul_add]
    omega
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  push_cast at h
  have eq : (2:ZMod p)^(e/2)=((2:ZMod p)^(p/2))^(r+m)*T := by
    rw [shift,pow_add,pow_mul,tt]
    push_cast
    rfl
  rw [eq] at h
  rcases qsn_euler pp op with pos|neg
  · refine ⟨V*T,0,Or.inl ⟨rfl,rfl⟩,?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [pos,one_pow,one_mul] at h
    simpa only [add_zero] using h
  refine ⟨0,V*T,Or.inr ⟨rfl,rfl⟩,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [neg,ob.neg_pow,one_pow,neg_one_mul,neg_sq,mul_neg,←sub_eq_add_neg] at h
  simpa only [add_zero] using (sub_eq_iff_eq_add.mp h)

theorem tgt_right (rp : r.Prime) (orr : Odd r) (em : Even m)
    (odd : Odd e) (fac : e=p*r) (gap : r=m*p+g) (hs : h+1=m+g)
    (tt : T=2^(h/2)) : ∃ j : ℕ, j<2 ∧ (tgtSign j T:ZMod r)*((2:ZMod r)^(e/2))^m=1 := by
  have eo := Nat.odd_iff.mp odd
  have ro := Nat.odd_iff.mp orr
  have mp := Nat.even_iff.mp (em.mul_right p)
  have mo := Nat.even_iff.mp em
  have oddmp : Odd (m*p+1) := Nat.odd_iff.mpr (by omega)
  have shift : h/2+e/2*m=(r/2)*(m*p+1) := by
    have one := congrArg (· * m) (show e/2*2+1=e by omega)
    have two := congrArg (· * (m*p+1)) (show r/2*2+1=r by omega)
    have hh : h/2*2+1=m+g := by omega
    rw [fac] at one ⊢
    nlinarith only [one,two,hh,gap]
  have eq : (T:ZMod r)*((2:ZMod r)^(e/2))^m =
      ((2:ZMod r)^(r/2))^(m*p+1) := by
    rw [tt]
    push_cast
    rw [←pow_mul,←pow_add,shift,pow_mul]
  rcases qsn_euler rp orr with pos|neg
  · refine ⟨0,by decide,?_⟩
    simp only [tgtSign,if_true,Int.cast_natCast,eq,pos,one_pow]
  refine ⟨1,by decide,?_⟩
  simp only [tgtSign,one_ne_zero,if_false,Int.cast_neg,Int.cast_natCast,neg_mul,eq,
    neg,oddmp.neg_pow,one_pow,neg_neg]

theorem tgt_sign_bit (k : ℕ) (side : (E=2*H*T ∧ F=0) ∨ (E=0 ∧ F=2*H*T)) :
    ∃ i : ℕ, i<2 ∧ (k:ℤ)*(E-F:ℤ)=2*tgtSign i (k*H*T) := by
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨0,by decide,?_⟩
    simp [tgtSign]
    ring
  refine ⟨1,by decide,?_⟩
  simp [tgtSign]
  ring

#print axioms tgt_left
#print axioms tgt_right
#print axioms tgt_sign_bit

end FiveSeedForest
