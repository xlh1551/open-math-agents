import DaffodilHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem elder_residue {r : ℤ} (H : NettleUpper e d f x j h q)
    (hu : u=j-x) (ht : 2*t=u+1) (odd : Odd e)
    (dm : d ≡ 1 [MOD e]) (res : (2:ℤ)^(e/2) ≡ r [ZMOD e]) :
    (q:ℤ) ≡ 2^u+(1-2^t*r)^2 [ZMOD e] := by
  have side : KalmiaSide e d j h u q (2^u) := Or.inr ⟨rfl,f,x,hu,H⟩
  have link := Int.natCast_modEq_iff.mpr (kalmia_partner side odd dm)
  push_cast at link
  have oe := Nat.odd_iff.mp odd
  have pw : (2:ℤ)^e=2*((2:ℤ)^(e/2))^2 := by
    rw [←pow_mul,←pow_succ',show e/2*2+1=e by omega]
  have pow2 : ((2:ℤ)^t)^2=2*2^u := by
    rw [←pow_mul,mul_comm t,ht,pow_succ']
  have lt := (res.mul_right (2^((u+3)/2))).add_right (q:ℤ)
  have rt := (((res.pow 2).mul_left 2).mul_right (2^u)).add_left (1+2^u)
  rw [pw] at link
  have id := lt.symm.trans (link.trans rt)
  rw [show (u+3)/2=t+1 by omega,pow_succ] at id
  apply Int.ModEq.add_left_cancel' (r*(2^t*2))
  convert id using 1
  linear_combination r^2*pow2

theorem elder_eq {r : ℤ} (res : (q:ℤ) ≡ 2^u+(1-2^t*r)^2 [ZMOD e])
    (small : q<e) (tiny : (2:ℤ)^u+(1-2^t*r)^2<e) :
    (q:ℤ)=2^u+(1-2^t*r)^2 := by
  unfold Int.ModEq at res
  rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast small),
    Int.emod_eq_of_lt (by positivity) tiny] at res

#print axioms elder_residue
#print axioms elder_eq

end FiveSeedForest
