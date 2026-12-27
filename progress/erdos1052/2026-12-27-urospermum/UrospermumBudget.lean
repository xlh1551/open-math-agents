import UrospermumPrior

open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def UroBudget (R B f : ℕ) : Prop :=
  144≤R ∧ B+3≤R ∧ 64*R≤2^f ∧ 64*R≤2^R ∧
    (B+1)*(2*R+1)*8*776057*2^((5*R+17)/18)*2^(B+3)≤2^(28+f)

theorem uro_budget_growth (t : ℕ) (ht : 7≤t) : 12*(t+1)≤2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    change 7≤t+1 at ht
    by_cases h : 7≤t
    · have hgrowth := ih h
      rw [pow_succ]
      omega
    · have ht7 : t+1=7 := by omega
      rw [ht7]
      decide

theorem uro_budget_of_bounds {R B f : ℕ} (hR : 144≤R) (hB : B≤3*R/5)
    (hsmall : R/20+7≤f) (hexp : B+2*(R/20)+(5*R+17)/18≤f) : UroBudget R B f := by
  let t := R/20
  have ht : 7≤t := by dsimp [t]; omega
  have hgrowth := uro_budget_growth t ht
  have hBpow : B+1≤2^t :=
    (show B+1≤12*(t+1) by dsimp [t]; omega).trans hgrowth
  have hRpow : 2*R+1≤2^(t+2) := calc
    _ ≤ 4*(12*(t+1)) := by dsimp [t]; omega
    _ ≤ 4*2^t := Nat.mul_le_mul_left _ hgrowth
    _ = _ := by
      rw [pow_add]
      exact Nat.mul_comm 4 (2^t)
  have h64 : 64*R≤2^(t+7) := calc
    _ ≤ 32*(2*R+1) := by omega
    _ ≤ 32*2^(t+2) := Nat.mul_le_mul_left _ hRpow
    _ = 2^5*2^(t+2) := rfl
    _ = _ := by
      rw [← pow_add]
      congr 1
      omega
  have hsmallF : t+7≤f := hsmall
  have hsmallR : t+7≤R := by dsimp [t]; omega
  refine ⟨hR, by omega, h64.trans (Nat.pow_le_pow_right (by decide) hsmallF),
    h64.trans (Nat.pow_le_pow_right (by decide) hsmallR), ?_⟩
  have hexp' : B+2*t+(5*R+17)/18≤f := hexp
  calc
    _ ≤ 2^t*2^(t+2)*8*2^20*2^((5*R+17)/18)*2^(B+3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hBpow hRpow)) (by decide)))
    _ = 2^t*2^(t+2)*2^3*2^20*2^((5*R+17)/18)*2^(B+3) := rfl
    _ = 2^(28+(B+2*t+(5*R+17)/18)) := by
      simp only [← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem uro_standard (R : ℕ) (h : 31+(7*R+8)/9<R) :
    UroBudget R (2*R/5) ((7*R+8)/9) := by
  have hR : 144≤R := by omega
  have hexp : 18*(2*R/5+2*(R/20)+(5*R+17)/18)≤14*R+17 := by omega
  exact uro_budget_of_bounds hR (by omega) (by omega) (by omega)

theorem uro_wide (R : ℕ) (h : 31+(44*R+44)/45<R) :
    UroBudget R (3*R/5) ((44*R+44)/45) := by
  have hR : 144≤R := by omega
  have hexp : 90*(3*R/5+2*(R/20)+(5*R+17)/18)≤88*R+88 := by omega
  exact uro_budget_of_bounds hR (by omega) (by omega) (by omega)

#print axioms uro_budget_growth
#print axioms uro_budget_of_bounds
#print axioms uro_standard
#print axioms uro_wide

end FiveSeedForest
