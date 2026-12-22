import IvyWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_count (m : ℕ) : 21^m*(ivyBase m).card≤4*29^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m<4
    · interval_cases m <;> rw [ivyBase,card_range] <;> decide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤m)
    have size : (ivyBase (m+4)).card≤(ivyBase (m+3)).card+(ivyBase m).card := by
      rw [ivyBase]
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    calc
      _ ≤ 21^(m+4)*((ivyBase (m+3)).card+(ivyBase m).card) := Nat.mul_le_mul_left _ size
      _ = 21*(21^(m+3)*(ivyBase (m+3)).card)+21^4*(21^m*(ivyBase m).card) := by ring
      _ ≤ 21*(4*29^(m+3))+21^4*(4*29^m) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (ih _ (by omega))) (Nat.mul_le_mul_left _ (ih _ (by omega)))
      _ ≤ 4*29^(m+4) := by rw [pow_add,pow_add];omega

theorem ivy_bound (m : ℕ) : 21^m*(ivyWords m).card≤16*29^m := by
  have cap := (Nat.mul_le_mul_left (21^(m+3)) (show (ivyWords m).card≤(ivyBase (m+3)).card
    from card_image_le)).trans (ivy_count (m+3))
  rw [pow_add,pow_add,mul_right_comm] at cap
  omega

theorem ivy_power (m : ℕ) : (ivyWords m).card^32≤2^128*(2^m)^15 := by
  have frac : 29^32 ≤ (21:ℕ)^32*2^15 := by decide
  have cap := Nat.pow_le_pow_left (ivy_bound m) 32
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm m 32,pow_mul,pow_mul] at cap
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(21^32)^m)
  apply cap.trans
  apply (Nat.mul_le_mul_left (16^32) (Nat.pow_le_pow_left frac m)).trans
  rw [mul_pow,←pow_mul (2:ℕ) 15 m,mul_comm 15 m,pow_mul (2:ℕ) m]
  rw [show (16:ℕ)^32=2^128 by decide]
  exact le_of_eq (by ring)

#print axioms ivy_count
#print axioms ivy_bound
#print axioms ivy_power

end FiveSeedForest
