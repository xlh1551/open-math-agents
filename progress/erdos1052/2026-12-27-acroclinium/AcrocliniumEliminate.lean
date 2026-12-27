import AcrocliniumPowers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_poly {m p q B C D H a b t x : ZMod r} [Fact r.Prime]
    (two : (2:ZMod r)≠0) (z : q+2*H*x=1+B+2*C*x^2)
    (f : q+2*H*D+2*p*b=1+B+2*C*D^2+2*p*a) (d : m*p+t=m) :
    m*C*x^2=m*H*x+(m*(C*D^2-H*D)+(m-t)*(a-b)) := by
  apply mul_left_cancel₀ two
  linear_combination -m*z+m*f+2*(a-b)*d

theorem acr_eliminate (rp : r.Prime) (ml : 3≤m) (mr : m<r)
    (gap : m*p+t=r+m) (alt : C=1 ∨ C=2^u)
    (md : q+2*H*x ≡ 1+2^u+2*C*x^2 [MOD r]) (right : D*x^m ≡ 1 [MOD r])
    (eq : q+2*H*D+2*p*b=1+2^u+2*C*D^2+2*p*a) :
    r∣(sldForm m D (m*C:ℕ) (m*H:ℕ) (acrL m t D C H a b)).natAbs := by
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
  have d : (m:ZMod r)*p+t=m := by
    rw [←Nat.cast_mul,←Nat.cast_add,gap,Nat.cast_add,ZMod.natCast_self,zero_add]
  have f := congrArg (fun i : ℕ => (i:ZMod r)) eq
  change ((q+2*H*D+2*p*b:ℕ):ZMod r)=((1+2^u+2*C*D^2+2*p*a:ℕ):ZMod r) at f
  apply sld_vanish (x:=(x:ZMod r))
  · push_cast
    exact mul_ne_zero mn cn
  · unfold acrL
    push_cast at z f ⊢
    exact acr_poly two z f d
  push_cast at y ⊢
  exact y

theorem acr_record (pp : p.Prime) (rp : r.Prime) (op : Odd p) (orr : Odd r) (om : Odd m)
    (ml : 3≤m) (mr : m<r) (fac : e=p*r) (gap : r=m*(p-1)+t) (tt : t=2*k+1)
    (dd : D=2^k) (alt : C=1 ∨ C=2^u) (eq8 : q ≡ 1+2^u [MOD 8])
    (md : q+2*H*2^(e/2) ≡ 1+2^u+2*C*(2^(e/2))^2 [MOD e]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ q+2*H*D+2*p*b=1+2^u+2*C*D^2+2*p*a ∧
      r∣(sldForm m D (m*C:ℕ) (m*H:ℕ) (acrL m t D C H a b)).natAbs := by
  have one := md.of_dvd (show p∣e by rw [fac];exact dvd_mul_right _ _)
  have two := md.of_dvd (show r∣e by rw [fac];exact dvd_mul_left _ _)
  have left := acr_left pp op orr om fac gap tt dd
  have right := acr_right rp op orr om fac gap tt dd
  obtain ⟨a,b,zero,eq⟩ := acr_signed op eq8 left one
  exact ⟨a,b,zero,eq,acr_eliminate rp ml mr (acr_shift op gap) alt two right eq⟩

#print axioms acr_poly
#print axioms acr_eliminate
#print axioms acr_record

end FiveSeedForest
