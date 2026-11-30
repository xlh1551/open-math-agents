import FiveBinaryCorrectionTail
namespace FiveSeedForest
open FiveNoFive ArithmeticFunction
open scoped ArithmeticFunction.Moebius
set_option maxHeartbeats 3000000

private theorem window_arithmetic {y R : ℚ} (y0 : 0<y) (y8 : y≤1/8)
    (lower : 1-2*y^3≤R) (upper : (1-2*y^3)*R≤1) :
    (1<(1+y)*R ∧ (1+y)*R<4/3) ∧
    (1-y<R/(1+y) ∧ 16*y<21*(1-R/(1+y))) := by
  have t2:=mul_le_mul_of_nonneg_left y8 y0.le
  have t3:=mul_le_mul_of_nonneg_left t2 y0.le
  have t4:=mul_le_mul_of_nonneg_left t3 y0.le
  have five : 0≤y^5 := by positivity
  let E:=1-2*y^3
  have ep : 0<E := by dsimp [E];nlinarith only [t3,t2,y8]
  have yp : 0<1+y := by linarith
  have low := mul_le_mul_of_nonneg_left lower yp.le
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith only [low,t4,t3,t2,y0]
  · apply (fun h => lt_of_mul_lt_mul_left (a:=E) h ep.le)
    have h:=mul_le_mul_of_nonneg_left upper yp.le
    dsimp [E] at *
    nlinarith only [h,t3,t2,y8]
  · apply (lt_div_iff₀ yp).mpr
    nlinarith only [lower,t3,t2,sq_pos_of_pos y0]
  · have needed : 21<(21-16*y)*(1+y)*E := by
      dsimp [E]
      nlinarith only [t2,t3,t4,five,y0]
    have enough : 21*R < (21-16*y)*(1+y) := by
      apply (fun h => lt_of_mul_lt_mul_left (a:=E) h ep.le)
      dsimp [E] at *
      nlinarith only [upper,needed]
    field_simp [yp]
    linarith

theorem block_window {d : ℕ} (odd : Odd d) (big : 3≤scale d) :
    let x:=normalizedBlock d
    let A:=(2:ℚ)^scale d
    (1<x ∧ x<4/3) ∨ (1-1/A<x ∧ 16/A<21*(1-x)) := by
  intro x A
  let y:=(1/2:ℚ)^scale d
  have small : y≤1/8 := calc
    _ ≤ (1/2:ℚ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) big
    _ = 1/8 := by norm_num
  obtain ⟨R,form,lo,hi⟩:=normalized_leading_factor odd
  have powEq : (1/2:ℚ)^(3*scale d)=y^3 := by rw [Nat.mul_comm,pow_mul]
  rw [powEq] at lo hi
  have h:=window_arithmetic (by dsimp [y];positivity : 0<y) small lo hi
  have src : normalizedBlock d=(1+y)^μ (rad d)*R:=form
  have yEq : y=1/A := by dsimp [y,A];rw [div_pow,one_pow]
  rcases moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr (radical_squarefree d)) with m|m
  · left
    change 1<normalizedBlock d ∧ normalizedBlock d<4/3
    simpa only [src,m,zpow_one] using h.1
  · right
    rw [m,zpow_neg_one,←div_eq_inv_mul] at src
    change 1-1/A<normalizedBlock d ∧ 16/A<21*(1-normalizedBlock d)
    rw [src,←yEq,show 16/A=16*y by rw [yEq];ring]
    exact h.2
end FiveSeedForest
#print axioms FiveSeedForest.block_window
