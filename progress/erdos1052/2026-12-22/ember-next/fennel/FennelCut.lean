import FennelLarge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_sub (hit : Y+f=M+N) (ev : M%b=0) (bp : 0<b) :
    (N+b-f%b)%b=Y%b := by
  have lt := Nat.mod_lt f bp
  have eq : N+b-f%b ≡ Y [MOD b] := by
    apply Nat.ModEq.add_right_cancel' (f%b)
    rw [Nat.sub_add_cancel (by omega)]
    unfold Nat.ModEq
    rw [Nat.add_mod_mod,hit,Nat.add_mod M,ev,zero_add,Nat.mod_mod,Nat.add_mod N b,
      Nat.mod_self,add_zero,Nat.mod_mod]
  exact eq

theorem fennel_cut (H : NettleUpper e d f x j h q) (legal : Ivy (d-1))
    (odd : Odd d) (large : 37≤e) (room : 37≤x+1) (Yeq : Y=(d-1)/2^u)
    (hit : Y+f=2^(x+1)+N) (rem : Y%15=r)
    (ib : b=2^i) (low : 3≤ i) (high : i≤37) (eq : d ≡ a [MOD b]) :
    fennelCut a b N r=false := by
  subst b
  have bp : 0<2^i := by positivity
  have ev : 2^(x+1)%2^i=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))
  have inv : d*(f%2^i) ≡ 1 [MOD 2^i] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod_mod,H.df,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : i≤e)),zero_add,Nat.mod_mod]
  by_contra! ok
  have cut : fennelCut a (2^i) N r=true := by simpa using ok
  simp only [fennelCut,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at cut
  have guess := yucca_inverse low odd (Nat.mod_lt _ bp) eq inv cut.1
  have digit := nerine_prefix legal (u+i)
  rw [pow_add,←Nat.div_div_eq_div_mul,←Yeq] at digit
  have nope := cut.2 (Y/2^i%15) (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using digit)
  have sum : (Y%2^i+2^i*(Y/2^i%15))%15=r := by
    rw [Nat.add_mod,Nat.mul_mod_mod,←Nat.add_mod,Nat.mod_add_div,rem]
  rw [guess,fennel_sub hit ev bp,sum] at nope
  simp at nope

#print axioms fennel_sub
#print axioms fennel_cut

end FiveSeedForest
