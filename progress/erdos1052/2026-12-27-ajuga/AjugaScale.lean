import AgrostemmaComplete
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y z : ℕ}

-- Choose a power of four on the log scale for every sufficiently large cutoff.
theorem ajg_scale (d T : ℕ) (pos : 0<d) :
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ t : ℕ, T≤t ∧ d*2^(2*t)≤Nat.log 2 H ∧ Nat.log 2 H<4*d*2^(2*t) := by
  refine ⟨2^(d*2^(2*T)),?_⟩
  intro H big
  let s := Nat.log 2 H
  have scale : d*2^(2*T)≤s := Nat.le_log_of_pow_le (by decide) big
  have floor : 2^(2*T)≤s/d := (Nat.le_div_iff_mul_le pos).mpr (by rwa [mul_comm])
  let z := Nat.log 2 (s/d)
  have bound : 2*T≤z := Nat.le_log_of_pow_le (by decide) floor
  let t := z/2
  have top : s/d<2^(2*t+2) :=
    Nat.lt_pow_of_log_lt (by decide) (show z<2*t+2 by unfold t;omega)
  have bot : 2^(2*t)≤s/d := by
    have nz : s/d≠0 := (lt_of_lt_of_le (by positivity) floor).ne'
    exact le_trans (Nat.pow_le_pow_right (by decide) (show 2*t≤z by unfold t;omega))
      (Nat.pow_log_le_self _ nz)
  refine ⟨t,by unfold t;omega,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp bot
  have := (Nat.div_lt_iff_lt_mul pos).mp top
  change s < 4*d*2^(2*t)
  rw [pow_add] at this
  exact this.trans_eq (by ring)

theorem ajg_parameters (C B L N m : ℕ) :
    ∃ H₀ : ℕ, ∀ H≥H₀, ∃ D R t x : ℕ, 16≤t ∧ x=2^(2*t) ∧ D=2^(16*C*C.factorial) ∧ C≤D ∧
      R=4*D.factorial ∧ R≤x ∧ 4*C*x+1≤x^2 ∧
      2*t*R.factorial*C*2^t≤x ∧ B+L+N+16≤x ∧ 2^(256*(m+1))≤x ∧
      64*(m+1)*x≤Nat.log 2 H ∧ Nat.log 2 H<256*(m+1)*x := by
  let D := 2^(16*C*C.factorial)
  let R := 4*D.factorial
  let T := 16+B+L+N+R+4*C+2*R.factorial*C+256*(m+1)
  obtain ⟨H₀,window⟩ := ajg_scale (64*(m+1)) T (by omega)
  refine ⟨H₀,?_⟩
  intro H high
  obtain ⟨t,big,low,up⟩ := window H high
  rw [show 4*(64*(m+1))=256*(m+1) by ring] at up
  have cd : C≤D := by
    have le := Nat.mul_le_mul_left (16*C) (show 1≤C.factorial from Nat.factorial_pos _)
    rw [mul_one] at le
    exact le_trans (by omega : C≤16*C*C.factorial) Nat.lt_two_pow_self.le
  unfold T at big
  have tiny : 2*R.factorial*C≤t := by omega
  let x := 2^(2*t)
  have tx : 2*t<x := Nat.lt_two_pow_self
  refine ⟨D,R,t,x,by omega,rfl,rfl,cd,rfl,by omega,?_,?_,by omega,?_,low,up⟩
  · rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · calc
      _ = (2*R.factorial*C*t)*2^t := by ring
      _ ≤ 2^t*2^t := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right t tiny).trans (agr_quadratic (by omega)))
      _ = _ := by unfold x;rw [←pow_add,two_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms ajg_scale
#print axioms ajg_parameters

end FiveSeedForest
