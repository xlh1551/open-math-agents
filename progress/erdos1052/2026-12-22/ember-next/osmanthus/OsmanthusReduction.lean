import OsmanthusRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ}

theorem osmanthus_reduce (odd : Odd N) (no : ¬(N:ℤ)∣(L:ℤ)*δ)
    (yes : (N:ℤ)∣((L*C:ℕ):ℤ)*δ) (inv : (N:ℤ)*d ≡ δ [ZMOD 2^j]) :
    ∃ (D : ℕ) (ξ : ℤ), D∣N ∧ D.Coprime ξ.natAbs ∧ ξ.natAbs≤δ.natAbs ∧
      ¬D∣L ∧ D∣L*C ∧ (D:ℤ)*d ≡ ξ [ZMOD 2^j] := by
  obtain ⟨G,D,E,gp,shape,eq,cop⟩ := osmanthus_ratio odd.pos δ.natAbs
  have gg : (G:ℤ)∣δ := Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact ⟨E,eq⟩)
  obtain ⟨ξ,ex⟩ := gg
  have abs : ξ.natAbs=E := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [←eq,ex,Int.natAbs_mul,Int.natAbs_natCast]
  refine ⟨D,ξ,⟨G,by rw [shape,mul_comm]⟩,by rw [abs];exact cop,
    by rw [abs,eq];exact Nat.le_mul_of_pos_left _ gp,?_,?_,?_⟩
  · intro dv
    apply no
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (osmanthus_scale gp shape eq cop _).mpr dv
  · have dv := Int.natAbs_dvd_natAbs.mpr yes
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at dv
    exact (osmanthus_scale gp shape eq cop _).mp dv
  rw [shape] at odd
  exact osmanthus_cancel (Nat.odd_mul.mp odd).1 shape ex inv

#print axioms osmanthus_reduce

end FiveSeedForest
