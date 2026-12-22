import UmberRough

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umber_split (hp : p.Prime) (pos : 0<y) (fac : y=p*r) (b : ℕ) :
    (umberDiv y b).card≤2*(umberDiv r b).card := by
  have rp : 0<r := by
    by_contra! no
    rw [fac,show r=0 by omega,mul_zero] at pos
    omega
  have sub : umberDiv y b⊆umberDiv r b ∪ (umberDiv r b).image (p*·) := by
    intro z mem
    obtain ⟨rz,dv⟩ := (umber_div pos).mp mem
    rw [fac] at dv
    apply mem_union.mpr
    by_cases hit : p∣z
    · obtain ⟨a,rfl⟩ := hit
      have ar := (Nat.mul_dvd_mul_iff_left hp.pos).mp dv
      exact Or.inr (mem_image.mpr ⟨a,(umber_div rp).mpr
        ⟨umber_down rz (dvd_mul_left _ _),ar⟩,rfl⟩)
    exact Or.inl ((umber_div rp).mpr ⟨rz,(hp.coprime_iff_not_dvd.mpr hit).symm.dvd_of_dvd_mul_left dv⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

#print axioms umber_split

end FiveSeedForest
