import OsmanthusQuotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ}

structure Osmanthus (D G T l : ℕ) : Prop where
  odd : Odd D
  base : G∣2^l-1
  shape : D=G*T
  large : 1<T
  pos : 0<l
  order : ∀ i : ℕ, 0 < i → (D∣2^(l*i)-1 ↔ T∣i)
  quotient : ∀ p : ℕ, p.Prime → p∣T → ∃ F : ℕ, D*F+1=2^(l*T) ∧ ¬p∣F ∧ 1<F

theorem osmanthus_period (odd : Odd Q) (lp : 0<l) (base : Q∣2^l-1)
    (div : D∣Q^n) (no : ¬D∣2^l-1) (yes : D∣(2^l-1)*C) :
    ∃ G T : ℕ, T∣C ∧ Osmanthus D G T l := by
  have od : Odd D := odd.pow.of_dvd_nat div
  obtain ⟨G,T,H,gp,tp,shape,eq,cop,tc⟩ := osmanthus_extra od.pos no yes
  exact ⟨G,T,tc,od,⟨H,eq⟩,shape,tp,lp,
    fun _ ip => osmanthus_order odd lp base div shape gp (by omega) eq cop ip,
    fun _ pp hit => osmanthus_quotient odd lp base div shape gp tp eq cop pp hit⟩

theorem osmanthus_size (rp : 4≤R) (qr : Q≤R) (pr : P.natAbs≤R) (low : n+1≤R)
    (ha : α.natAbs≤R^2) (hb : β.natAbs≤R^4) (hc : γ.natAbs≤R^4)
    (rt : R<2^a) (w : ℕ) :
    (P*ulmusH Q (2^w) n (ulmusCoeff α β γ)).natAbs<2^(n*w+(3*n+3)*a+1) := by
  have aux := Nat.mul_le_mul_left P.natAbs (ulmus_size Q (by positivity : 0<(2:ℕ)^w) n
    (ulmusCoeff α β γ))
  push_cast at aux
  rw [←pow_mul,←mul_assoc,←Int.natAbs_mul] at aux
  have bd := larkspur_delta rp qr pr low ha hb hc
  have cap := Nat.pow_le_pow_left rt.le (3*n+3)
  have le := Nat.mul_le_mul_right (2^(w*n)) ((Nat.le_add_right _ _).trans (bd.trans cap))
  rw [←pow_mul,←pow_add,show a*(3*n+3)+w*n=n*w+(3*n+3)*a by ring] at le
  exact (aux.trans le).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

#print axioms osmanthus_period
#print axioms osmanthus_size

end FiveSeedForest
