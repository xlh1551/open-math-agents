import AmaranthDivisors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem amaranth_maximum (bound : ∀ M : ℕ, 0 < M → M.divisors.card^h ≤ C*M)
    (w A : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ T^h ≤ C*2^(w+2*A+2) ∧
      ∀ M : ℕ, 0 < M → M < 2^(w+2*A+2) → M.divisors.card ≤ T := by
  let X := 2^(w+2*A+2)
  have one : 1 ∈ Ico 1 X := mem_Ico.mpr ⟨le_rfl,one_lt_pow₀ (by decide) (by omega)⟩
  obtain ⟨M,hm,top⟩ := (Ico 1 X).exists_max_image (fun n : ℕ => n.divisors.card) ⟨1,one⟩
  obtain ⟨pos,sz⟩ := mem_Ico.mp hm
  exact ⟨M.divisors.card,by simpa using top 1 one,
    (bound M pos).trans (Nat.mul_le_mul_left _ sz.le),fun n hp hs => top n (mem_Ico.mpr ⟨hp,hs⟩)⟩

theorem amaranth_power (count : 33^t*L ≤ B*40^t)
    (frac : 40^h ≤ 33^h*2^c) : L^h ≤ B^h*2^(c*t) := by
  have p := Nat.pow_le_pow_left count h
  have q := Nat.pow_le_pow_left frac t
  rw [mul_pow,mul_pow,←pow_mul (40:ℕ),←pow_mul (33:ℕ)] at p
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm h t] at q
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 33^(t*h))
  apply p.trans
  rw [mul_left_comm (33^(t*h))]
  exact Nat.mul_le_mul_left _ q

#print axioms amaranth_maximum
#print axioms amaranth_power

end FiveSeedForest
