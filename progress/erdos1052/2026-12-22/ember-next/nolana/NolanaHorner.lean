import NolanaRepair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}


theorem nolana_horner (ρ ξ η : ℤ) (n h : ℕ) (f : ℕ → ℤ)
    (prior : ∀ i<n, ρ^(h+i+1)∣ξ*f i) :
    ξ*ulmusH ρ η n f ≡ η^n*(ξ*f n) [ZMOD ρ^(h+n+1)] := by
  induction n generalizing f h with
  | zero => rw [ulmusH,pow_zero,one_mul]
  | succ n ih =>
    have step : ∀ i<n, ρ^(h+1+i+1)∣ξ*ulmusTail f i := by
      intro i hi
      rw [show h+1+i+1=h+(i+1)+1 by omega]
      exact prior (i+1) (by omega)
    have tail := (ih (h+1) (ulmusTail f) step).mul_left η
    rw [show h+1+n+1=h+(n+1)+1 by omega,←mul_assoc η (η^n),←pow_succ'] at tail
    have extra := prior 0 (by omega)
    rw [Nat.add_zero] at extra
    obtain ⟨y,eq⟩ := extra
    rw [ulmusH,mul_add,show ξ*(ρ^(n+1)*f 0)=ρ^(h+(n+1)+1)*y by
      rw [show h+(n+1)+1=n+1+(h+1) by omega,pow_add ρ (n+1) (h+1),mul_assoc _ (ρ^(h+1)),←eq,mul_left_comm ξ],
      mul_left_comm ξ η]
    exact (Int.add_modEq_right_iff.mpr (dvd_mul_right _ _)).trans tail

theorem nolana_divides (Q w n : ℕ) (odd : Odd Q) (ξ : ℤ) (f : ℕ → ℤ)
    (prior : ∀ i<n, (Q:ℤ)^(i+1)∣ξ*f i) :
    (Q:ℤ)^(n+1)∣ξ*ulmusH Q (2^w) n f ↔ (Q:ℤ)^(n+1)∣ξ*f n := by
  have eq := nolana_horner Q ξ (2^w) n 0 f (by simpa using prior)
  rw [Nat.zero_add] at eq
  have h := eq.dvd
  constructor
  · intro dv
    have term := dvd_add h dv
    rw [sub_add_cancel] at term
    have na := Int.natAbs_dvd_natAbs.mpr term
    rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_pow,show Int.natAbs 2=2 by rfl,←pow_mul] at na
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact (((Nat.coprime_two_right.mpr odd).pow_left _).pow_right _).dvd_of_dvd_mul_left na
  intro dv
  have term := dvd_sub (dvd_mul_of_dvd_right dv (((2:ℤ)^w)^n)) h
  rwa [sub_sub_cancel] at term

#print axioms nolana_horner
#print axioms nolana_divides

end FiveSeedForest
