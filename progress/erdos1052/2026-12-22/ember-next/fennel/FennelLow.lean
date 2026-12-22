import FennelBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_y (H : NettleUpper e d f x j h q) (legal : Ivy (d-1))
    (ux : u=j-x) (em : 1=e%4) (xm : (x+1)%4=t%4)
    (off : m+1=u+t) (deep : 16≤m) (quot : n=(q-1)/2^(m-16))
    (le : c+t≤17) : fennelY t n c=(d-1)/2^(u-c)%15 := by
  have dp := H.big
  have := nerine_fifteen legal
  have dm : d%15=1 := by omega
  have mod := congrArg (· % 15) H.df
  rw [Nat.mul_mod,dm,one_mul,Nat.mod_mod,Nat.add_mod,nerine_cycle e,←em,←Nat.add_mod] at mod
  have fm : f ≡ 2^1+1 [MOD 15] := mod
  have xp : 2^(x+1) ≡ 2^t [MOD 15] := by
    unfold Nat.ModEq
    rw [nerine_cycle (x+1),nerine_cycle t,xm]
  have div : n/2^(17-t-c)=(q-1)/2^(u-c) := by
    rw [quot,Nat.div_div_eq_div_mul,←pow_add,show m-16+(17-t-c)=u-c by omega]
  have hit := (fm.symm.mul_left (2^c)).add_left ((d-1)/2^(u-c))
  rw [nerine_shift H (by omega : j-x=u-c+c),←div] at hit
  exact endive_diff (hit.trans ((xp.mul_left (2^c)).add_right _))

theorem fennel_low (H : NettleUpper e d f x j h q) (legal : Ivy (d-1))
    (eight : d%8=1) (large : 15≤e) (room : 15≤x+1)
    (ux : u=j-x) (em : 1=e%4) (xm : (x+1)%4=t%4) (size : t≤17)
    (off : m+1=u+t) (deep : 16≤m) (quot : n=(q-1)/2^(m-16)) :
    let N := n/2^(17-t)
    let y := fennelY t n 0
    fennelLow t n=true ∧ (d-1)/2^u+f=2^(x+1)+N ∧ (d-1)/2^u%15=y := by
  intro N y
  have hit := nerine_shift H (by omega : j-x=u+0)
  rw [pow_zero,one_mul,one_mul] at hit
  have eq : N=(q-1)/2^u := by
    unfold N
    rw [quot,Nat.div_div_eq_div_mul,←pow_add,show m-16+(17-t)=u by omega]
  rw [←eq] at hit
  have bottom := endive_bottom H legal eight large room rfl hit
  have zero : y=(d-1)/2^u%15 := fennel_y H legal ux em xm off deep quot (by omega : 0+t≤17)
  refine ⟨?_,hit,zero.symm⟩
  rw [←zero] at bottom
  simp only [fennelLow,Bool.and_eq_true,List.all_eq_true]
  refine ⟨bottom.1,?_⟩
  intro i hi
  have lt := List.mem_range.mp hi
  rw [fennel_y H legal ux em xm off deep quot (by omega : i+t≤17)]
  exact endive_digit legal _

#print axioms fennel_y
#print axioms fennel_low

end FiveSeedForest
