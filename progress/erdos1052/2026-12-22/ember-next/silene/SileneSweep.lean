import SileneDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem silene_sweep (legal : Ivy (d-1)) (odd : Odd D) (pos : 0<l) (sq : D∣(2^l-1)^2)
    (room : a+226*l+3≤J) (states : ∀ i≤224, Primrose D d J ξ (a+l*i) (f i))
    (no : ∀ i, 0 < i → i≤16 → f i≠f 0) : False := by
  have steps : ∀ i<224, f i ≡ (1+(2^l-1))*f (i+1) [MOD D] := by
    intro i it
    have hi := states (i+1) it
    rw [Nat.mul_succ,←add_assoc] at hi
    rw [Nat.add_sub_of_le (Nat.one_le_pow l 2 (by decide))]
    exact primrose_shift odd (states i it.le) hi
  obtain ⟨A,y,yp,cap,hit⟩ := silene_progression odd.pos (fun i hi => (states i hi).bound)
    (fun i hi => silene_affine sq steps hi) no
  obtain ⟨v,b,unit,eq⟩ := Nat.exists_eq_two_pow_mul_odd yp.ne'
  have lp : 0<2^l-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) pos.ne')
  have vt : v<2*l := by
    have lt : 2^v<2^(2*l) := by
      rw [mul_comm 2 l,pow_mul]
      exact (Nat.le_mul_of_pos_right _ unit.pos).trans_lt (eq ▸
        (show y<D by omega).trans_le ((Nat.le_of_dvd (pow_pos lp 2) sq).trans
          (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
  apply silene_digits legal odd unit (A:=A) (v:=v)
  intro k kt
  obtain ⟨i,ib,hi⟩ := hit k kt
  have fit := Nat.mul_le_mul_left l ib
  rw [mul_comm l 224] at fit
  refine ⟨a+l*i,?_⟩
  rw [←eq,←hi]
  exact (states i ib).bits.of_dvd (pow_dvd_pow _ (by omega))

#print axioms silene_sweep

end FiveSeedForest
