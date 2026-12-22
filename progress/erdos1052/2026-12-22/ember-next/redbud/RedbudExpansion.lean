import RedbudCube

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ ξ η : ℤ} {f : ℕ → ℤ}

theorem redbud_expansion (odd : Odd Q) (op : Odd P) (big : 1<Q)
    (units : ∀ p : ℕ, p.Prime → p∣Q → (¬(p:ℤ)∣P) ∧
      (¬(p:ℤ)∣P^2*2^t))
    (rp : 4≤R) (qr : 2*Q≤R) (pr : P.natAbs≤R)
    (ha : α.natAbs≤R^2) (hb : (β*Q).natAbs≤R^4) (hc : (P^2*2^t).natAbs≤R^4)
    (eq : P*q=(Q:ℤ)+α*2^w+β*(2^w)^2)
    (main : (q:ℤ)*d ≡ 1+2^t*(2^w)^2*(d:ℤ)^2 [ZMOD (2:ℤ)^j])
    (lp : 0<l) (base : Q∣2^l-1) (lq : l≤Q) (room : 2*l*w≤j) (rt : R<2^a) :
    ∃ (n D G T : ℕ) (ξ : ℤ), 0<n ∧ n+2≤2*l ∧ D∣Q^(n+1) ∧
      Q^(n+1)∣(2^l-1)^3 ∧ T∣(2^l-1)^2 ∧ Osmanthus D G T l ∧ D.Coprime ξ.natAbs ∧
      ξ.natAbs<2^(n*w+(3*n+3)*a+1) ∧ (D:ℤ)*d ≡ ξ [ZMOD 2^((n+1)*w)] := by
  obtain ⟨n,np,hi,sq,no⟩ := redbud_defect odd big units β lp rfl base w
  have fit := (Nat.mul_le_mul_right w (show n+1≤2*l by omega)).trans room
  have link := main.of_dvd (pow_dvd_pow (2:ℤ) fit)
  rw [mul_comm (n+1),pow_mul] at link
  have inv := larkspur_expand odd op w n eq link
  rw [←pow_mul,mul_comm w (n+1),←Int.natCast_pow] at inv
  rw [←Int.natCast_pow] at no
  have yes : ((Q^(n+1):ℕ):ℤ)∣(((2^l-1)*(2^l-1)^2:ℕ):ℤ) := by
    rw [show (2^l-1:ℕ)^3=(2^l-1)*(2^l-1)^2 by ring] at sq
    exact_mod_cast sq
  obtain ⟨D,ξ,div,cop,le,nd,dv,md⟩ := osmanthus_reduce odd.pow no (dvd_mul_of_dvd_left yes _) inv
  obtain ⟨G,T,tc,data⟩ := osmanthus_period odd lp base div nd dv
  exact ⟨n,D,G,T,ξ,np,hi,div,sq,tc,data,cop,
    le.trans_lt (osmanthus_size rp (by omega) pr (by omega) ha hb hc rt w),md⟩

#print axioms redbud_expansion

end FiveSeedForest
