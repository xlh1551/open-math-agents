import AntirrhinumBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {Z H : ℕ} {W : Finset ℕ}

theorem atr_growth (zp : 0<Z) (cover : AlyCover Z) (hp : 0<H)
    (big : 15872≤Nat.log 2 H) (sub : W⊆range (H+1)) (ok : ∀ e∈W,17≤e → AtrSafe e) :
    (W.card:ℚ)^2*(Nat.log 2 H:ℚ)^3*(alyEuler Z)^4≤(520*31744^3:ℚ)*(H:ℚ)^2 := by
  let s := Nat.log 2 H/15872
  have sp : 0<s := by unfold s;omega
  have low : 512*(31*s) ≤ Nat.log 2 H := by unfold s;omega
  have high : Nat.log 2 H ≤ 31744*s := by unfold s;omega
  have room : 2^(512*(31*s)) ≤ H+1 :=
    (Nat.pow_le_pow_right (by decide : 0<2) low).trans
      ((Nat.pow_log_le_self 2 hp.ne').trans (Nat.le_succ _))
  have bound := atr_bound sp zp cover room sub ok
  have lg : (Nat.log 2 H:ℚ) ≤ 31744*s := by exact_mod_cast high
  have twice : ((H+1:ℕ):ℚ)≤2*(H:ℚ) := by exact_mod_cast (show H+1≤2*H by omega)
  calc
    _ ≤ (W.card:ℚ)^2*(31744*(s:ℚ))^3*(alyEuler Z)^4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) lg 3) (sq_nonneg _))
        (by positivity)
    _ = 31744^3*((W.card:ℚ)^2*(s:ℚ)^3*(alyEuler Z)^4) := by ring
    _ ≤ 31744^3*(130*((H+1:ℕ):ℚ)^2) := mul_le_mul_of_nonneg_left bound (by norm_num)
    _ ≤ 31744^3*(130*(2*(H:ℚ))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) twice 2) (by norm_num)) (by norm_num)
    _ = _ := by ring

theorem atr_cover (B : ℕ) : ∃ Z : ℕ, 0<Z ∧ ∀ p : ℕ,p.Prime → p≤B → p∣Z :=
  ⟨B.factorial,Nat.factorial_pos _,fun _ pp le => Nat.dvd_factorial pp.pos le⟩

theorem atr_uniform : ∃ C : ℕ, 0<C ∧ ∀ H : ℕ, 15872≤Nat.log 2 H →
    ∀ W : Finset ℕ, W⊆range (H+1) → (∀ e∈W,17≤e → AtrSafe e) →
      W.card^2*(Nat.log 2 H)^3≤C*H^2 := by
  obtain ⟨Z,zp,cover⟩ := atr_cover (2^64)
  have ep := aly_euler_pos Z
  have den : 0<(alyEuler Z)^4 := pow_pos ep _
  obtain ⟨C,hC⟩ := exists_nat_gt ((520*31744^3:ℚ)/(alyEuler Z)^4)
  have cp : (0:ℚ)<C := lt_trans (by positivity) hC
  refine ⟨C,by exact_mod_cast cp,?_⟩
  intro H big W sub ok
  have hp : 0<H := by
    by_contra! h
    simp [show H=0 by omega] at big
  have k := (div_lt_iff₀ den).mp hC
  have result : (W.card:ℚ)^2*(Nat.log 2 H:ℚ)^3 ≤ (C:ℚ)*(H:ℚ)^2 := by
    apply le_of_mul_le_mul_right _ den
    calc
      _ ≤ (520*31744^3:ℚ)*(H:ℚ)^2 := atr_growth zp cover hp big sub ok
      _ ≤ (C:ℚ)*(alyEuler Z)^4*(H:ℚ)^2 := mul_le_mul_of_nonneg_right k.le (sq_nonneg _)
      _ = _ := by ring
  exact_mod_cast result

#print axioms atr_growth
#print axioms atr_cover
#print axioms atr_uniform

end FiveSeedForest
