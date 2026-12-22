import UrenaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vb_no_one (D : Waterlily d j h m q) (wm : m=w+2) (edge : 2*a=w+1)
    (am : A+1=2^(a+1)) (one : 2*q=A^2+1) : False := by
  have ap : 0<A := by
    have h : 1≤2^a := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ'] at am
    omega
  have eq : (2^a)^2=2*2^w := by rw [←pow_mul,mul_comm a 2,edge,pow_succ']
  have id : A^2*(2^(a+1))^2*q=4*(2*q)*(A^2*1)*2^(m-2) := by
    rw [pow_succ' 2 a,mul_pow,eq,show m-2=w by omega]
    ring
  have time : a+1+2*(a+1)≤2*m+3 := by omega
  have near : 2^(2*(a+1))*(elmDistance (2*q) (A^2*1))^2<2*(2*q+A^2*1) := by
    have diff : elmDistance (2*q) (A^2*1)=1 := by unfold elmDistance;omega
    rw [diff,one_pow,mul_one,mul_comm 2 (a+1),pow_mul,←am]
    nlinarith only [one,ap,Nat.zero_le ((A-1)^2),
      congrArg (fun x : ℕ => x^2) (show A-1+1=A by omega),show A-1+1=A by omega]
  obtain ⟨V,t,sum,cuts⟩ := qm_prefix D ap (by omega) time id (by omega) near
  have zero := tilia_period D.legal ap (by decide : 0<1)
    (by rw [mul_one];exact am : A*1+1=2^(a+1)) le_rfl cuts
  rw [one_mul] at zero
  rw [pow_succ'] at am
  have phase := tilia_phase D am (by rw [pow_succ',mul_one] : 2^(a+1)=2*2^a*1) sum zero
  have val : A^2+4*2^a=4*(2^a)^2+1 := by
    nlinarith only [am,congrArg (fun v : ℕ => v^2) am]
  have cycle := nerine_cycle a
  unfold Nat.ModEq at phase
  have cases := Nat.mod_lt a (by decide : 0<4)
  generalize a%4=r at cycle cases
  interval_cases r <;> norm_num at cycle <;> omega

#print axioms vb_no_one

end FiveSeedForest
