import QuesneliaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rdk_not_three (fac : e=p*r) (res : e%6=1) (gap : 2*p=r+g) : g≠3 := by
  have h : (p%6)*(r%6)%6=1 := by rwa [fac,Nat.mul_mod] at res
  have tab : ∀ a<6,∀ b<6,a*b%6=1 → a=b ∧ a≠3 := by decide +kernel
  have := tab _ (Nat.mod_lt p (by decide : 0<6)) _ (Nat.mod_lt r (by decide : 0<6)) h
  omega

theorem rdk_clear {B C T V q x : ZMod p} (h : q+V*x=1+B+2*C*x^2) :
    T^2*q+V*T*(T*x)=T^2*(1+B)+2*C*(T*x)^2 := by
  calc
    _ = T^2*(q+V*x) := by ring
    _ = _ := by rw [h];ring

theorem rdk_left (pp : p.Prime) (op : Odd p) (orr : Odd r)
    (fac : e=p*r) (gap : 2*p=r+g) (tt : T=2^(g/2))
    (md : q+V*2^(e/2) ≡ 1+B+2*C*(2^(e/2))^2 [MOD p]) :
    ∃ E F : ℕ, ((E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T)) ∧
      T^2*q+E ≡ T^2*(1+B)+2*C+F [MOD p] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp orr
  have ob : Odd (r+2) := Nat.odd_iff.mpr (by omega)
  have shift : g/2+e/2=(p/2)*(r+2) := by
    rw [hlsPrior_kalmia_half op orr fac,mul_add]
    omega
  have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  push_cast at cast
  have h := rdk_clear (T:=(T:ZMod p)) cast
  have eq : (T:ZMod p)*(2:ZMod p)^(e/2)=((2:ZMod p)^(p/2))^(r+2) := by
    rw [tt]
    push_cast
    rw [←pow_add,shift,pow_mul]
  rw [eq] at h
  rcases qsn_euler pp op with pos|neg
  · refine ⟨V*T,0,Or.inl ⟨rfl,rfl⟩,?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    simpa only [pos,one_pow,mul_one,add_zero] using h
  refine ⟨0,V*T,Or.inr ⟨rfl,rfl⟩,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [neg,ob.neg_pow,one_pow,neg_sq,one_pow,mul_one,mul_neg_one,←sub_eq_add_neg] at h
  simpa only [add_zero] using sub_eq_iff_eq_add.mp h

theorem rdk_right (rp : r.Prime) (orr : Odd r) (odd : Odd e)
    (fac : e=p*r) (gap : 2*p=r+g) (tt : T=2^(g/2)) :
    ∃ P N : ℕ, ((P=1 ∧ N=0) ∨ (P=0 ∧ N=1)) ∧
      (2^(e/2))^2+N*T ≡ P*T [MOD r] := by
  have ro := Nat.odd_iff.mp orr
  have eo := Nat.odd_iff.mp odd
  have shift : e/2*2=(r/2*2)*p+r/2+g/2 := by
    have eq : r/2*2+1=r := by omega
    have mul := congrArg (· * p) eq
    rw [add_mul,one_mul,mul_comm r p,←fac] at mul
    omega
  have eq : ((2:ZMod r)^(e/2))^2 =
      (((2:ZMod r)^(r/2))^2)^p*(2:ZMod r)^(r/2)*T := by
    rw [tt]
    push_cast
    rw [←pow_mul,shift,pow_add,pow_add,pow_mul,pow_mul]
  rcases qsn_euler rp orr with pos|neg
  · refine ⟨1,0,Or.inl ⟨rfl,rfl⟩,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    push_cast
    simp only [eq,pos,one_pow,one_mul,zero_mul,add_zero]
  refine ⟨0,1,Or.inr ⟨rfl,rfl⟩,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  simp only [eq,neg,neg_sq,one_pow,one_mul,neg_one_mul,neg_add_cancel,zero_mul]

#print axioms rdk_not_three
#print axioms rdk_clear
#print axioms rdk_left
#print axioms rdk_right

end FiveSeedForest
