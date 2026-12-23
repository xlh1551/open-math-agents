import LavateraPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def lavDigit (M v : ℕ) : Bool :=
  (v%15 == 0) || ((v+M*1)%15 == 0) || ((v+M*3)%15 == 0) || ((v+M*7)%15 == 0)

theorem lav_digit (zero : z%15=0)
    (digit : z/M%15=0 ∨ z/M%15=1 ∨ z/M%15=3 ∨ z/M%15=7) :
    lavDigit M (z%M)=true := by
  have eq := ((Nat.mod_modEq (z/M) 15).mul_left M).add_left (z%M)
  rw [Nat.mod_add_div] at eq
  unfold Nat.ModEq at eq
  rw [zero] at eq
  simp only [lavDigit,Bool.or_eq_true,beq_iff_eq]
  rcases digit with h|h|h|h <;> rw [h] at eq
  · rw [mul_zero,add_zero] at eq
    exact Or.inl (Or.inl (Or.inl eq))
  · exact Or.inl (Or.inl (Or.inr eq))
  · exact Or.inl (Or.inr eq)
  exact Or.inr eq

theorem lav_mod (H : DorRun e d u g m t f x q a) (le : i≤27) :
    ((d-1)%2^i+1)*(2^i+2^(t-3)-((d-1)/2^u)%2^i) ≡ 1 [MOD 2^i] := by
  have big := H.main.main.big
  have lg := H.main.large
  have shift := cms_shift H.main
  rw [H.low] at shift
  have ht := (dor_wei_phase H).1
  have xp := lav_ex H
  have low := H.main.main.high
  have dv := pow_dvd_pow 2 (by omega : i≤x+1)
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  have tiny := Nat.mod_lt ((d-1)/2^u) (by positivity : 0<(2:ℕ)^i)
  have sub : 2^i+2^(t-3)-((d-1)/2^u)%2^i ≡ f [MOD 2^i] := by
    apply Nat.ModEq.add_right_cancel' (((d-1)/2^u)%2^i)
    rw [Nat.sub_add_cancel (tiny.le.trans (Nat.le_add_right _ (2^(t-3)))),add_comm f]
    have z := (Nat.mod_modEq ((d-1)/2^u) (2^i)).add_right f
    rw [shift] at z
    exact (((dvd_refl (2^i)).modEq_zero_nat.trans dv.zero_modEq_nat).add_right _).trans z.symm
  have eq := pre.mul sub
  rw [H.main.main.df] at eq
  exact eq.trans (by simpa only [zero_add] using
    ((pow_dvd_pow 2 (by omega : i≤e)).modEq_zero_nat.add_right 1))

theorem lav_child (z i : ℕ) :
    ∃ b∈[0,1], z%2^(i+1)=z%2^i+2^i*b := by
  have pos : 0<(2:ℕ)^i := by positivity
  have lt := Nat.mod_lt z (by positivity : 0<(2:ℕ)^(i+1))
  have h := Nat.mod_add_div (z%2^(i+1)) (2^i)
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ i))] at h
  have bd : z%2^(i+1)/2^i<2 := by
    rw [Nat.div_lt_iff_lt_mul pos,mul_comm 2]
    rwa [pow_succ] at lt
  have bit : ∀ k : ℕ, k<2 → k∈[0,1] := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact ⟨_,bit _ bd,h.symm⟩

#print axioms lav_digit
#print axioms lav_mod
#print axioms lav_child

end FiveSeedForest
