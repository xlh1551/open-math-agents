import SolidagoRecurrence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y Z a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sld_seq_cast {J W L : ℤ} {α β : ZMod r}
    (sum : α+β=W) (prod : α*β=(J:ZMod r)*(-(L:ZMod r))) (n : ℕ) :
    (sldSeq J W L n:ZMod r)=α^n+β^n := by
  have cross : (J:ZMod r)*L=-(α*β) := by rw [prod];ring
  refine sld_induct (P:=fun i => (sldSeq J W L i:ZMod r)=α^i+β^i) ?_ ?_ ?_ n
  · norm_num [sldSeq]
  · simpa only [sldSeq,pow_one] using sum.symm
  intro i ih ih'
  rw [sld_seq_step]
  push_cast
  rw [ih,ih',←sum,cross]
  simp only [pow_succ]
  ring

theorem sld_norm {J W L T : ℤ} {x : ZMod r}
    (poly : (J:ZMod r)*x^2=(W:ZMod r)*x+L) (power : (T:ZMod r)*x^m=1) :
    (J:ZMod r)^m*(sldForm m T J W L:ZMod r)=0 := by
  let α := (J:ZMod r)*x
  let β := (W:ZMod r)-α
  have sum : α+β=W := by unfold β;ring
  have prod : α*β=(J:ZMod r)*(-(L:ZMod r)) := by
    unfold β α
    linear_combination -(J:ZMod r)*poly
  have first : (J:ZMod r)^m-(T:ZMod r)*α^m=0 := by
    unfold α
    rw [mul_pow,mul_left_comm,power,mul_one,sub_self]
  have pair := congrArg (· ^ m) prod
  rw [mul_pow,mul_pow] at pair
  calc
    _ = ((J:ZMod r)^m-(T:ZMod r)*α^m)*((J:ZMod r)^m-(T:ZMod r)*β^m) := by
      unfold sldForm
      push_cast
      rw [sld_seq_cast sum prod]
      linear_combination -(T:ZMod r)^2*pair
    _ = 0 := by rw [first,zero_mul]

theorem sld_vanish {J W L T : ℤ} {x : ZMod r} [Fact r.Prime]
    (jn : (J:ZMod r)≠0) (poly : (J:ZMod r)*x^2=(W:ZMod r)*x+L)
    (power : (T:ZMod r)*x^m=1) : r∣(sldForm m T J W L).natAbs := by
  have cast := (mul_eq_zero.mp (sld_norm poly power)).resolve_left (pow_ne_zero m jn)
  have dv := (CharP.intCast_eq_zero_iff (ZMod r) r _).mp cast
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv

theorem sld_poly {m g p q B C H T a b x : ZMod r} [Fact r.Prime]
    (two : (2:ZMod r)≠0) (z : q+2*H*x=1+B+2*C*x^2)
    (f : q+2*H*T+8*p*b=1+B+2*C*T^2+8*p*a) (d : m*p+g=0) :
    m*C*x^2=m*H*x+(m*C*T^2+4*g*b-(m*H*T+4*g*a)) := by
  apply mul_left_cancel₀ two
  apply sub_eq_zero.mp
  calc
    _ = m*(1+B+2*C*x^2-(q+2*H*x)) +
        m*(q+2*H*T+8*p*b-(1+B+2*C*T^2+8*p*a)) + 8*(a-b)*(m*p+g) := by ring
    _ = 0 := by rw [f,z,d];ring

theorem sld_eliminate (rp : r.Prime) (ml : 3≤m) (mr : m<r)
    (gap : r=m*p+g) (alt : C=1 ∨ C=2^u)
    (md : q+2*H*x ≡ 1+B+2*C*x^2 [MOD r]) (right : T*x^m ≡ 1 [MOD r])
    (eq : q+2*H*T+8*p*b=1+B+2*C*T^2+8*p*a) : r∣sldDelta m g C H T a b := by
  let : Fact r.Prime := ⟨rp⟩
  have tn : ((2:ℕ):ZMod r)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun dv => by have := Nat.le_of_dvd (by decide : 0<2) dv;omega
  have two : (2:ZMod r)≠0 := by simpa using tn
  have mn : (m:ZMod r)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun dv => mr.not_ge (Nat.le_of_dvd (by omega) dv)
  have cn : (C:ZMod r)≠0 := by
    rcases alt with low|high
    · rw [low,Nat.cast_one];exact one_ne_zero
    rw [high,Nat.cast_pow]
    exact pow_ne_zero _ tn
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  have y := (ZMod.natCast_eq_natCast_iff _ _ _).mpr right
  have d : ((m*p+g:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr ⟨1,by omega⟩
  have f := congrArg (fun k : ℕ => (k:ZMod r)) eq
  change ((q+2*H*T+8*p*b:ℕ):ZMod r)=((1+B+2*C*T^2+8*p*a:ℕ):ZMod r) at f
  unfold sldDelta
  apply sld_vanish (x:=(x:ZMod r))
  · push_cast
    exact mul_ne_zero mn cn
  · unfold sldL
    push_cast at z d f ⊢
    exact sld_poly two z f d
  push_cast at y ⊢
  exact y

#print axioms sld_seq_cast
#print axioms sld_norm
#print axioms sld_vanish
#print axioms sld_poly
#print axioms sld_eliminate

end FiveSeedForest
