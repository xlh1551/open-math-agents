import AbutilonPowers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_poly {m p q B C D H M a b t x : ZMod r}
    (z : q+2*H*x=1+B+2*C*x^2) (f : M*q+D*H+p*b=M*(1+B)+C+p*a)
    (d : m*p=m+t) (sq : D^2=2*M) :
    m*D^2*C*x^2=m*D^2*H*x+(m*C+(m+t)*a-(m*D*H+(m+t)*b)) := by
  linear_combination -m*M*z+m*f+(a-b)*d+(m*C*x^2-m*H*x)*sq

theorem abt_eliminate (rp : r.Prime) (ml : 3≤m) (mr : m<r)
    (gap : m*p=r+m+t) (dd : D=2^k) (sq : D^2=2*M) (alt : C=1 ∨ C=2^u)
    (md : q+2*H*x ≡ 1+2^u+2*C*x^2 [MOD r]) (right : x^m ≡ D [MOD r])
    (eq : M*q+D*H+p*b=M*(1+2^u)+C+p*a) :
    r∣(abtY m D (m*D^2*C:ℕ) (m*D^2*H:ℕ) (abtL m t D C H a b)).natAbs := by
  let : Fact r.Prime := ⟨rp⟩
  have nz (i : ℕ) (ip : 0 < i) (ir : i < r) : (i:ZMod r)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun dv => ir.not_ge (Nat.le_of_dvd ip dv)
  have two : (2:ZMod r)≠0 := nz 2 (by decide) (by omega)
  have dn : (D:ZMod r)≠0 := by
    rw [dd,Nat.cast_pow]
    exact pow_ne_zero _ two
  have mn := nz m (by omega) mr
  have cn : (C:ZMod r)≠0 := by
    rcases alt with rfl|rfl
    · exact nz 1 (by decide) (by omega)
    rw [Nat.cast_pow]
    exact pow_ne_zero _ two
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  have y := (ZMod.natCast_eq_natCast_iff _ _ _).mpr right
  have d : (m:ZMod r)*p=m+t := by
    rw [←Nat.cast_mul,gap,Nat.cast_add,Nat.cast_add,ZMod.natCast_self,zero_add]
  have s := congrArg (fun i : ℕ => (i:ZMod r)) sq
  change ((D^2:ℕ):ZMod r)=((2*M:ℕ):ZMod r) at s
  have f := congrArg (fun i : ℕ => (i:ZMod r)) eq
  change ((M*q+D*H+p*b:ℕ):ZMod r)=((M*(1+2^u)+C+p*a:ℕ):ZMod r) at f
  apply abt_vanish (x:=(x:ZMod r))
  · push_cast
    exact mul_ne_zero (mul_ne_zero mn (pow_ne_zero 2 dn)) cn
  · unfold abtL
    push_cast at z f s ⊢
    exact abt_poly z f d s
  push_cast at y ⊢
  exact y

theorem abt_record (pp : p.Prime) (rp : r.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (ml : 3≤m) (mr : m<r) (fac : e=p*r) (gap : r+t=m*(p-1)) (tt : t+1=2*k)
    (dd : D=2^k) (mm : M=2^t) (alt : C=1 ∨ C=2^u)
    (md : q+2*H*2^(e/2) ≡ 1+2^u+2*C*(2^(e/2))^2 [MOD e]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ M*q+D*H+p*b=M*(1+2^u)+C+p*a ∧
      r∣(abtY m D (m*D^2*C:ℕ) (m*D^2*H:ℕ) (abtL m t D C H a b)).natAbs := by
  have one := md.of_dvd (show p∣e by rw [fac];exact dvd_mul_right _ _)
  have two := md.of_dvd (show r∣e by rw [fac];exact dvd_mul_left _ _)
  have left := abt_left pp op orr om fac gap tt dd
  have right := abt_right rp op orr om fac gap tt dd
  have sq := abt_square tt dd mm
  obtain ⟨a,b,zero,eq⟩ := abt_signed sq left one
  exact ⟨a,b,zero,eq,abt_eliminate rp ml mr (abt_shift op gap) dd sq alt two right eq⟩

#print axioms abt_poly
#print axioms abt_eliminate
#print axioms abt_record

end FiveSeedForest
