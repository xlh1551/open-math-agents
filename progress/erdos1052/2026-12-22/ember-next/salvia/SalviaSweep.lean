import SalviaDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem salvia_sweep (bad : PoppyBad e d) (legal : Ivy (d-1))
    (H : Osmanthus D G T l) (cube : D∣(2^l-1)^3)
    (cop : D.Coprime ξ.natAbs) (inv : (D:ℤ)*d ≡ ξ [ZMOD 2^J])
    (sz : ξ.natAbs<2^a) (room : a+67108864*l+12≤J)
    (path : ∀ i≤67092480+1, Primrose D d J ξ (a+l*i) (f i)) : False := by
  obtain ⟨bd,aff,no⟩ := redbud_sequence (N:=67092480) bad legal H cube cop inv sz (by omega) (by decide) path
  obtain ⟨A,y,yp,cap,hit⟩ := salvia_progression H.odd.pos bd aff no
  obtain ⟨v,b,unit,eq⟩ := Nat.exists_eq_two_pow_mul_odd yp.ne'
  have lp : 0<2^l-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) H.pos.ne')
  have vt : v<3*l := by
    have lt : 2^v<2^(3*l) := by
      rw [mul_comm 3 l,pow_mul]
      exact (Nat.le_mul_of_pos_right _ unit.pos).trans_lt (eq ▸
        (show y<D by omega).trans_le ((Nat.le_of_dvd (pow_pos lp 3) cube).trans
          (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
  apply salvia_digits H.odd unit (A:=A) (v:=v)
  intro k kt
  obtain ⟨i,ib,hi⟩ := hit k kt
  have fit := Nat.mul_le_mul_left l ib
  rw [mul_comm l 67092480] at fit
  have right := path (i+1) (by omega)
  rw [Nat.mul_succ,←add_assoc] at right
  rw [←eq,←hi]
  exact salvia_difference legal H.odd (path i (by omega)) right (by omega)

#print axioms salvia_sweep

end FiveSeedForest
