import QuillAssign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

attribute [local irreducible] quillAll

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem quill_estimate (N a b A : ℕ) (le : a≤b)
    (win : ∀s m : ℕ, s≤Nat.log 2 N → a*(2*m)≤(a+b)*s → m≤s+A) :
    33^(Nat.log 2 N+A)*(poppyPairs N a b).card≤2^30*40^(Nat.log 2 N+A) := by
  apply quill_pair_count
  · rintro ⟨e,d⟩ h
    exact (poppy_mem.mp h).2.1
  · rintro ⟨e,d⟩ h
    exact Nat.log_mono_right (poppy_mem.mp h).1
  rintro ⟨e,d⟩ h
  obtain ⟨size,bad,_⟩ := poppy_mem.mp h
  obtain ⟨_,m,_,_,_,_,_,_,eq,_⟩ := poppy_data bad
  have bound := poppy_band le h
  rw [←eq] at bound
  change poppyWidth e d≤2*(Nat.log 2 e+A)
  have := win _ m (Nat.log_mono_right size) bound
  omega

theorem quill_power (size : 0<N) (count : 33^t*L≤2^30*40^t)
    (frac : 40^r≤33^r*2^c) (le : c*(t*k)≤d*Nat.log 2 N) :
    L^(r*k)≤2^(30*(r*k))*N^d := by
  have bd := Nat.pow_le_pow_left frac (t*k)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,show r*(t*k)=t*(r*k) by ring,
    pow_mul 40 t,pow_mul 33 t] at bd
  have pow := Nat.pow_le_pow_right (by decide : 0<2) le
  rw [mul_comm d,pow_mul (2:ℕ) (Nat.log 2 N)] at pow
  have upper := pow.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 size.ne') d)
  have step := Nat.pow_le_pow_left count (r*k)
  rw [mul_pow,mul_pow,←pow_mul (2:ℕ) 30] at step
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(33^t)^(r*k))
  apply step.trans
  apply (Nat.mul_le_mul_left _ bd).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper)

#print axioms quill_estimate
#print axioms quill_power

end FiveSeedForest
