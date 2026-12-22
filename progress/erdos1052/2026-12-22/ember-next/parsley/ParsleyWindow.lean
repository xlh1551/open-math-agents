import ParsleyCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem parsley_cube_growth (high : 33≤s) : (62*s)^3<2^s := by
  induction s,high using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h := Nat.pow_le_pow_left (by omega : 16*(62*(s+1))≤17*(62*s)) 3
    rw [mul_pow 16,mul_pow 17] at h
    rw [pow_succ 2 s]
    omega

theorem parsley_window (bad : PoppyBad e d) (gt : 1<p) (dv : p∣e)
    (big : 225≤a) (le : p≤a) (high : 32≤Nat.log 2 e)
    (band : e≤2*bayWidth d+25*Nat.log 2 e) : e≤62*Nat.log 2 e*a^2 := by
  have width : elmDistance e (2*bayWidth d)≤25*Nat.log 2 e := by
    obtain ⟨gap,upper⟩ := poppy_width bad
    unfold elmDistance at upper ⊢
    by_cases h : e<2*bayWidth d
    · have := upper h
      omega
    omega
  by_cases sm : p<23
  · apply (sedge_data bad gt dv).trans
    calc
      _ ≤ 14*22^2*(25*Nat.log 2 e) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
      _ ≤ 62*Nat.log 2 e*225^2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)
  have lg : Nat.log 2 p≤Nat.log 2 e := Nat.log_mono_right (sedge_index bad gt dv).2.2
  have step := oregano_failure bad (by omega) dv
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<100)
  calc
    _ ≤ 100*(max (8*Nat.log 2 p+16) (elmDistance e (2*bayWidth d)+Nat.log 2 e+3)*tansyLift p) :=
      Nat.mul_le_mul_left _ step
    _ = 10*max (8*Nat.log 2 p+16) (elmDistance e (2*bayWidth d)+Nat.log 2 e+3)*
        (10*tansyLift p) := by ring
    _ ≤ 261*Nat.log 2 e*(23*a^2) := Nat.mul_le_mul (by omega) (parsley_rate big le)
    _ = 6003*(Nat.log 2 e*a^2) := by ring
    _ ≤ 6200*(Nat.log 2 e*a^2) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

#print axioms parsley_cube_growth
#print axioms parsley_window

end FiveSeedForest
