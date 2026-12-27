import ZygophyllumPowers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zph_poly {m p q B C H a b x : ZMod r}
    (z : q+2*H*x=1+B+2*C*x^2)
    (f : 2*q+2*H+p*b=2*(1+B)+C+p*a) (d : m*p=m+1) :
    4*m*C*x^2=4*m*H*x+(m*C+(m+1)*a-(2*m*H+(m+1)*b)) := by
  linear_combination -2*m*z+m*f+(a-b)*d

theorem zph_eliminate (rp : r.Prime) (ml : 3≤m) (mr : m<r) (rr : 4<r)
    (gap : m*p=r+m+1) (alt : C=1 ∨ C=2^u)
    (md : q+2*H*x ≡ 1+2^u+2*C*x^2 [MOD r]) (right : x^m ≡ 2 [MOD r])
    (eq : 2*q+2*H+p*b=2*(1+2^u)+C+p*a) :
    r∣(zphY m (4*m*C:ℕ) (4*m*H:ℕ) (zphL m C H a b)).natAbs := by
  let : Fact r.Prime := ⟨rp⟩
  have nz (i : ℕ) (ip : 0 < i) (ir : i < r) : (i:ZMod r)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun dv => ir.not_ge (Nat.le_of_dvd ip dv)
  have four : (4:ZMod r)≠0 := by simpa using nz 4 (by decide) rr
  have mn := nz m (by omega) mr
  have cn : (C:ZMod r)≠0 := by
    rcases alt with rfl|rfl
    · exact nz _ (by decide) (by omega)
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (nz 2 (by decide) (by omega))
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr md
  have y := (ZMod.natCast_eq_natCast_iff _ _ _).mpr right
  have d : (m:ZMod r)*p=m+1 := by
    rw [←Nat.cast_mul,gap,Nat.cast_add,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  have f := congrArg (fun k : ℕ => (k:ZMod r)) eq
  change ((2*q+2*H+p*b:ℕ):ZMod r)=((2*(1+2^u)+C+p*a:ℕ):ZMod r) at f
  apply zph_vanish (x:=(x:ZMod r))
  · push_cast
    exact mul_ne_zero (mul_ne_zero four mn) cn
  · unfold zphL
    push_cast at z f ⊢
    exact zph_poly z f d
  push_cast at y ⊢
  exact y

theorem zph_record (pp : p.Prime) (rp : r.Prime) (op : Odd p) (orr : Odd r)
    (om : Odd m) (ml : 3≤m) (fac : e=p*r) (gap : r+1=m*(p-1)) (alt : C=1 ∨ C=2^u)
    (md : q+2*H*2^(e/2) ≡ 1+2^u+2*C*(2^(e/2))^2 [MOD e]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ 2*q+2*H+p*b=2*(1+2^u)+C+p*a ∧
      r∣(zphY m (4*m*C:ℕ) (4*m*H:ℕ) (zphL m C H a b)).natAbs := by
  have bound : m*2≤m*(p-1) :=
    Nat.mul_le_mul_left _ (by have := pp.two_le;have := Nat.odd_iff.mp op;omega)
  have one := md.of_dvd (show p∣e by rw [fac];exact dvd_mul_right _ _)
  have two := md.of_dvd (show r∣e by rw [fac];exact dvd_mul_left _ _)
  have left := zph_left pp op orr om fac gap
  have right := zph_right rp op orr om fac gap
  obtain ⟨a,b,zero,eq⟩ := zph_signed left one
  exact ⟨a,b,zero,eq,zph_eliminate rp ml (by omega) (by omega) (zph_shift op gap) alt two right eq⟩

#print axioms zph_poly
#print axioms zph_eliminate
#print axioms zph_record

end FiveSeedForest
