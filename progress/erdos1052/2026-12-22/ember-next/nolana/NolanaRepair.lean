import NolanaLate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}


theorem nolana_repair {ρ : ℤ} (α β γ ξ : ℤ) (n : ℕ)
    (dv : ρ∣ξ) (prior : ∀ i<n, ρ^(i+1)∣ξ*ulmusCoeff α (β*ρ) γ i) :
    ρ^(n+1)∣ρ^2*((n:ℤ)+2)*(ξ*ulmusCoeff α (β*ρ) γ n) := by
  by_cases small : n≤2
  · have aux : ρ^(n+1)∣ρ^2*ξ := by
      apply (pow_dvd_pow ρ (show n+1≤2+1 by omega)).trans
      rw [pow_succ]
      exact mul_dvd_mul (dvd_refl _) dv
    rw [mul_mul_mul_comm]
    exact dvd_mul_of_dvd_left aux _
  by_cases third : n=3
  · subst n
    exact nolana_third α β γ ξ prior
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤n by omega)
  rw [add_comm 4] at prior ⊢
  exact nolana_late α β γ ξ m prior

#print axioms nolana_repair

end FiveSeedForest
