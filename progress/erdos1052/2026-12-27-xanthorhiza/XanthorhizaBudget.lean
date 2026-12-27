import WahlenbergiaComplete

open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem xrh_budget_growth (t : ℕ) (ht : 8≤t) : 12*(t+1)≤2^(t-1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    change 8≤t+1 at ht
    by_cases h : 8≤t
    · have hgrowth := ih h
      have hpow : t+1-1=(t-1)+1 := by omega
      change 12*(t+1+1)≤2^(t+1-1)
      rw [hpow, pow_succ]
      omega
    · have ht8 : t+1=8 := by omega
      change 12*(t+1+1)≤2^(t+1-1)
      rw [ht8]
      decide

theorem xrh_budget_of_bounds {R B f : ℕ} (hR : 144≤R) (hB : B≤3*R/5)
    (hsmall : R/20+8≤f) (hexp : B+2*(R/20)+(5*R+17)/18≤f)
    (hfirst : R/20=7 → B+1≤64) : UroBudget R B (f-1) := by
  let t := R/20
  have ht : 7≤t := by dsimp [t]; omega
  have hgrowth := uro_budget_growth t ht
  have hBpow : B+1≤2^(t-1) := by
    by_cases ht7 : t=7
    · rw [ht7]
      exact hfirst ht7
    have hBt : B+1≤12*(t+1) := by dsimp [t]; omega
    exact hBt.trans (xrh_budget_growth t (by omega))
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
  have hsmallF : t+7≤f-1 := by dsimp [t]; omega
  have hsmallR : t+7≤R := by dsimp [t]; omega
  refine ⟨hR, by omega, h64.trans (Nat.pow_le_pow_right (by decide) hsmallF),
    h64.trans (Nat.pow_le_pow_right (by decide) hsmallR), ?_⟩
  have hexp' : B+2*t+(5*R+17)/18≤f := hexp
  calc
    _ ≤ 2^(t-1)*2^(t+2)*8*2^20*2^((5*R+17)/18)*2^(B+3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hBpow hRpow)) (by decide)))
    _ = 2^(t-1)*2^(t+2)*2^3*2^20*2^((5*R+17)/18)*2^(B+3) := rfl
    _ = 2^(27+(B+2*t+(5*R+17)/18)) := by
      simp only [← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem xrh_standard (R : ℕ) (h : 31+(7*R+8)/9<R) :
    UroBudget R (2*R/5) (((7*R+8)/9)-1) := by
  have hR : 144≤R := by omega
  have hexp : 18*(2*R/5+2*(R/20)+(5*R+17)/18)≤14*R+17 := by omega
  exact xrh_budget_of_bounds hR (by omega) (by omega) (by omega) (by omega)

theorem xrh_wide (R : ℕ) (h : 31+(44*R+44)/45<R) :
    UroBudget R (3*R/5) (((44*R+44)/45)-1) := by
  have hR : 144≤R := by omega
  have hexp : 90*(3*R/5+2*(R/20)+(5*R+17)/18)≤88*R+88 := by omega
  exact xrh_budget_of_bounds hR (by omega) (by omega) (by omega) (by omega)

#print axioms xrh_budget_growth
#print axioms xrh_budget_of_bounds
#print axioms xrh_standard
#print axioms xrh_wide

end FiveSeedForest
