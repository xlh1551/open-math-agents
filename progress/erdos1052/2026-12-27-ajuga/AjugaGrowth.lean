import AjugaScale
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y z : ℕ}

theorem ajg_size (large : 16≤x) (cap : P≤2^(10*x)) (lo : x^4<Y) (hi : Y≤x^4+P)
    (small : X<P*(8*Y+1)) (idx : i≤2^a) (space : 2*a+40*x+20≤s) :
    x<agsNorm (X+P*(8*Y+1)*i) Y ∧ agsNorm (X+P*(8*Y+1)*i) Y≤2^s := by
  have xp : 0<x := by omega
  have xl : x≤x^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right xp (show 1≤4 by decide))
  have xu : x^4≤2^(10*x) := by
    have h := Nat.pow_le_pow_left x.lt_two_pow_self.le 4
    rw [←pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have vv : 8*Y+1≤2^(10*x+5) := by
    have pos : 0<2^(10*x) := by positivity
    rw [pow_add]
    omega
  have u : 8*(X+P*(8*Y+1)*i)≤2^(a+20*x+9) := by
    have pv := Nat.mul_le_mul cap vv
    have ii : 1+i≤2^(a+1) := by
      rw [pow_succ]
      have : 0<2^a := by positivity
      omega
    calc
      _ ≤ 8*(P*(8*Y+1)*(1+i)) := by rw [mul_add _ 1 i,mul_one];omega
      _ ≤ 8*(2^(10*x)*2^(10*x+5)*2^(a+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pv ii)
      _ = _ := by
        rw [show (8:ℕ)=2^3 by decide,←pow_add,←pow_add,←pow_add]
        congr 1
        omega
  have v : 8*Y+1≤2^(a+20*x+9) := vv.trans (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · have b := ags_large (X:=X+P*(8*Y+1)*i) lo
    omega
  calc
    _ ≤ (2^(a+20*x+9))^2+2^(a+20*x+9)*2^(a+20*x+9)+(2^(a+20*x+9))^2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left u _) (Nat.mul_le_mul u v))
        (Nat.pow_le_pow_left v _)
    _ ≤ (2^(a+20*x+9))^2*2^2 := by rw [←pow_two];omega
    _ = 2^((a+20*x+9)*2+2) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem ajg_budget (K L m s x : ℕ) (lx : L≤x) (upper : s<256*(m+1)*x) :
    L+4*x+K*s≤4*(256*(m+1)*K+3)*x := by
  have := Nat.mul_le_mul_left K upper.le
  rw [show 4*(256*(m+1)*K+3)*x=4*(K*(256*(m+1)*x))+12*x by ring]
  omega

theorem ajg_space (large : 16≤x) (lower : 64*(m+1)*x≤s) :
    ∃ a : ℕ, 2*a+40*x+20≤s ∧ m*(s+1)≤2*a*(m+1) := by
  let a := s/2-24*x
  have slack : 2*m+48*x*(m+1)+1≤s := by nlinarith
  have full : 48*x≤s := by nlinarith
  have ub : s≤2*a+48*x+1 := by unfold a;omega
  refine ⟨a,by unfold a;omega,?_⟩
  have := Nat.mul_le_mul_right (m+1) ub
  nlinarith

#print axioms ajg_size
#print axioms ajg_budget
#print axioms ajg_space

end FiveSeedForest
