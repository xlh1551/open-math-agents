import SalviaExchange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem salvia_progression (dp : 0<D) (bd : ∀ i ≤ 67092480, f i<D)
    (aff : ∀ i ≤ 67092480, f i+i*X ≡ f 0 [MOD D]) (no : ∀ i, 0 < i → i≤8192 → f i≠f 0) :
    ∃ A y : ℕ, 0<y ∧ 8192*y<D ∧ ∀ k<4096, ∃ i ≤ 67092480, f i=A+k*y := by
  have per : ∀ i, 0 < i → i≤8192 → ¬D∣i*X := by
    intro i ip small dv
    have step : f i+i*X ≡ f i [MOD D] := Nat.add_modEq_left_iff.mpr dv
    exact no i ip small ((step.symm.trans (aff i (by omega))).eq_of_lt_of_lt
      (bd i (by omega)) (bd 0 (by decide)))
  obtain ⟨h,y,small,yp,hi,orient⟩ := salvia_short dp per
  have mid := bd 33546240 (by decide)
  by_cases low : 2*f 33546240≤D
  · refine ⟨f 33546240,y,yp,hi,?_⟩
    intro k kt
    obtain ⟨i,ib,hit⟩ := (salvia_move aff small orient kt).1
    have le := Nat.mul_le_mul_right y (show k≤4095 by omega)
    exact ⟨i,ib,hit.eq_of_lt_of_lt (bd i ib) (by omega)⟩
  refine ⟨f 33546240-4095*y,y,yp,hi,?_⟩
  intro k kt
  obtain ⟨i,ib,hit⟩ := (salvia_move aff small orient (show 4095-k<4096 by omega)).2
  have eq : f 33546240-4095*y+k*y+(4095-k)*y=f 33546240 := by
    rw [Nat.sub_mul];have := Nat.mul_le_mul_right y (show k≤4095 by omega);omega
  have md : f i ≡ f 33546240-4095*y+k*y [MOD D] :=
    Nat.ModEq.add_right_cancel' ((4095-k)*y) (by rwa [eq])
  exact ⟨i,ib,md.eq_of_lt_of_lt (bd i ib) (by omega)⟩

#print axioms salvia_progression

end FiveSeedForest
