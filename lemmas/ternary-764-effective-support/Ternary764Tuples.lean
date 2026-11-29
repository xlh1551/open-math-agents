import Ternary764Support
import Mathlib.Order.WellQuasiOrder
open Finset
namespace Ternary764

def ratio (q : ℕ) : ℚ := 1+1/(q:ℚ)

private theorem ratio_pos (q : ℕ) : 0<ratio q := by unfold ratio;positivity

private theorem ratio_anti {q r : ℕ} (pos : 0<q) (leq : q≤r) : ratio r≤ratio q := by
  have pos' : (0:ℚ)<q := by exact_mod_cast pos
  exact add_le_add_right (one_div_le_one_div_of_le pos' (by exact_mod_cast leq)) _

private theorem binary_ratio_strict {a b : ℕ} (lt : a<b) : ratio (2^b)<ratio (2^a) := by
  unfold ratio
  push_cast
  exact add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) lt)) _

/-- Dickson's lemma bounds the binary exponent in a normalized product of fixed length. -/
theorem bounded_tuples (m : ℕ) (C : ℚ) (posC : 0<C) :
    ∃ A : ℕ, ∀ a h v : ℕ, ∀ f : Fin m → ℕ, (∀i,0<f i) →
      C*ratio (2^a)*(∏i,ratio (f i))=2^h*3^v → a≤A := by
  classical
  by_contra! miss
  choose a h v f positive eq far using miss
  let x (i : ℕ) : (Fin m → ℕ) × ℕ × ℕ := (f i,h i,v i)
  obtain ⟨g,mono⟩ := (wellQuasiOrdered_le (α:=(Fin m → ℕ) × ℕ × ℕ)).exists_monotone_subseq x
  let i := g 0
  let j := g (a i+1)
  have farj : a i<a j := by
    have h1 : a i+1≤j := g.strictMono.id_le _
    have := far j
    omega
  have ordered : x i≤x j := mono _ _ (Nat.zero_le _)
  obtain ⟨fund,hd,vd⟩ := ordered
  have ratios : (∏z,ratio (f j z))≤∏z,ratio (f i z) :=
    Finset.prod_le_prod (fun z _ => (ratio_pos _).le) (fun z _ => ratio_anti (positive i z) (fund z))
  have drop : C*ratio (2^(a j))*(∏z,ratio (f j z)) < C*ratio (2^(a i))*(∏z,ratio (f i z)) := by
    have h1 := mul_lt_mul_of_pos_left (binary_ratio_strict farj) posC
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (Finset.prod_pos fun z _ => ratio_pos _))
      (mul_le_mul_of_nonneg_left ratios (mul_nonneg posC.le (ratio_pos _).le))
  rw [eq j,eq i] at drop
  have up : (2:ℚ)^(h i)*3^(v i)≤2^(h j)*3^(v j) :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hd) (pow_le_pow_right₀ (by norm_num) vd) (by positivity) (by positivity)
  exact (not_lt_of_ge up) drop
end Ternary764
