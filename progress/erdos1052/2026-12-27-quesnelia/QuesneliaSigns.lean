import ProteaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qsn_euler (pp : p.Prime) (op : Odd p) :
    (2:ZMod p)^(p/2)=1 ∨ (2:ZMod p)^(p/2) = -1 := by
  let : Fact p.Prime := ⟨pp⟩
  have po := Nat.odd_iff.mp op
  have two : (2:ZMod p)≠0 := by
    have := pp.two_le
    have lo : ¬p∣2 := fun dv => by have := Nat.le_of_dvd (by decide : 0<2) dv;omega
    have : ((2:ℕ):ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp lo
    simpa using this
  exact ZMod.pow_div_two_eq_neg_one_or_one p two

theorem qsn_partner (H : KalmiaSide e d j h u q C)
    (odd : Odd e) (dm : d ≡ 1 [MOD L]) :
    q+2^((u+3)/2)*2^(e/2) ≡ 1+2^u+2*C*(2^(e/2))^2 [MOD L] := by
  have parity := Nat.odd_iff.mp odd
  have aux := kalmia_partner H odd dm
  have pw : (2:ℕ)^e=2*(2^(e/2))^2 := by
    rw [←pow_mul,←pow_succ',show e/2*2+1=e by omega]
  rwa [pw,mul_right_comm 2 ((2^(e/2))^2) C,add_comm _ q,mul_comm (2^(e/2))] at aux

theorem qsn_left (pp : p.Prime) (op : Odd p) (orr : Odd r)
    (fac : e=p*r) (gap : r=2*p+g) (tt : T=2^((g+1)/2))
    (md : q+V*2^(e/2) ≡ 1+B+2*C*(2^(e/2))^2 [MOD p]) :
    ∃ E F : ℕ, ((E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T)) ∧
      q+E ≡ 1+B+2*C*T^2+F [MOD p] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp orr
  have ob : Odd (r+2) := Nat.odd_iff.mpr (by omega)
  have shift : e/2=(p/2)*(r+2)+(g+1)/2 := by
    rw [hlsPrior_kalmia_half op orr fac,mul_add]
    omega
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  push_cast at h
  have eq : (2:ZMod p)^(e/2)=((2:ZMod p)^(p/2))^(r+2)*T := by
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

theorem qsn_right (rp : r.Prime) (orr : Odd r) (odd : Odd e)
    (fac : e=p*r) (gap : r=2*p+g) (tt : T=2^((g+1)/2)) :
    ∃ P N : ℕ, ((P=1 ∧ N=0) ∨ (P=0 ∧ N=1)) ∧
      T*(2^(e/2))^2+N ≡ P [MOD r] := by
  have ro := Nat.odd_iff.mp orr
  have eo := Nat.odd_iff.mp odd
  have shift : (g+1)/2+e/2*2=(r/2*2)*p+r/2 := by
    have eq : r/2*2+1=r := by omega
    have mul := congrArg (· * p) eq
    rw [add_mul,one_mul,mul_comm r p,←fac] at mul
    omega
  have eq : (T:ZMod r)*((2:ZMod r)^(e/2))^2 =
      (((2:ZMod r)^(r/2))^2)^p*(2:ZMod r)^(r/2) := by
    rw [tt]
    push_cast
    rw [←pow_mul,←pow_add,shift,pow_add,pow_mul,pow_mul]
  rcases qsn_euler rp orr with pos|neg
  · refine ⟨1,0,Or.inl ⟨rfl,rfl⟩,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    push_cast
    simp only [eq,pos,one_pow,one_mul,add_zero]
  refine ⟨0,1,Or.inr ⟨rfl,rfl⟩,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [eq,neg,neg_sq,one_pow,one_pow,one_mul,neg_add_cancel]

theorem qsn_crt (op : Odd p) (even : 2∣T) (four : 4∣V) (eight : q ≡ 1+B [MOD 8])
    (side : (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T))
    (one : q+E ≡ 1+B+2*C*T^2+F [MOD p]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ q+E+8*p*b=1+B+2*C*T^2+F+8*p*a := by
  have co : Nat.Coprime 8 p := (Nat.coprime_two_left.mpr op).pow_left 3
  have v : 8∣V*T := mul_dvd_mul four even
  have e : 8∣E ∧ 8∣F := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨v,dvd_zero _⟩
    exact ⟨dvd_zero _,v⟩
  have c : 8∣2*C*T^2 := by
    obtain ⟨t,ht⟩ := even
    exact ⟨C*t^2,by rw [ht];ring⟩
  have md : q+E ≡ 1+B+2*C*T^2+F [MOD 8] := by
    have aux := eight.add e.1.modEq_zero_nat
    have rhs := (c.modEq_zero_nat.add_left (1+B)).add e.2.modEq_zero_nat
    simp only [add_zero] at aux rhs
    exact aux.trans rhs.symm
  exact prt_signed ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨md,one⟩)

#print axioms qsn_euler
#print axioms qsn_partner
#print axioms qsn_left
#print axioms qsn_right
#print axioms qsn_crt

end FiveSeedForest
