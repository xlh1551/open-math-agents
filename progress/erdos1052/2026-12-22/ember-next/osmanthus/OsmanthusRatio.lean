import NolanaDefect

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ}

theorem osmanthus_ratio (np : 0<N) (a : ℕ) :
    ∃ G D E : ℕ, 0<G ∧ N=G*D ∧ a=G*E ∧ D.Coprime E := by
  let G := N.gcd a
  have gp : 0<G := Nat.gcd_pos_of_pos_left a np
  exact ⟨G,N/G,a/G,gp,(Nat.mul_div_cancel' (Nat.gcd_dvd_left N a)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right N a)).symm,Nat.coprime_div_gcd_div_gcd gp⟩

theorem osmanthus_scale (gp : 0<G) (shape : N=G*D)
    (eq : a=G*E) (cop : D.Coprime E) (b : ℕ) :
    N∣b*a ↔ D∣b := by
  rw [shape,eq,mul_left_comm b, Nat.mul_dvd_mul_iff_left gp]
  exact ⟨cop.dvd_of_dvd_mul_right,fun dv => dvd_mul_of_dvd_left dv _⟩

theorem osmanthus_cancel (og : Odd G) (shape : N=G*D) (eq : δ=(G:ℤ)*ξ)
    (inv : (N:ℤ)*d ≡ δ [ZMOD 2^j]) : (D:ℤ)*d ≡ ξ [ZMOD 2^j] := by
  have cop : IsCoprime (2:ℤ) (G:ℤ) := by
    obtain ⟨a,ha⟩ := og
    exact ⟨-(a:ℤ),1,by rw [ha];push_cast;ring⟩
  apply Int.modEq_iff_dvd.mpr
  apply cop.pow_left.dvd_of_dvd_mul_right
  have hit := inv.dvd
  rw [shape,eq,Int.natCast_mul] at hit
  rwa [show (ξ-(D:ℤ)*d)*G=(G:ℤ)*ξ-(G:ℤ)*D*d by ring]

#print axioms osmanthus_ratio
#print axioms osmanthus_scale
#print axioms osmanthus_cancel

end FiveSeedForest
