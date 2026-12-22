import ZamiaUniform

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aster_coprime {S : Finset ℕ} (ok : ZephyrValid g S) :
    Nat.Coprime (∏p∈S,p) 12 := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨pp,big,_⟩ := ok p hp
  apply pp.coprime_iff_not_dvd.mpr
  rw [show 12=3*4 by decide]
  intro hit
  rcases pp.dvd_mul.mp hit with a|a
  · have := Nat.le_of_dvd (by decide : 0<3) a
    omega
  have := Nat.le_of_dvd (by decide : 0<4) a
  omega

theorem aster_tail {f : ℕ → ℚ} {r : ℚ} (pos : 0<L) (co : L.Coprime 12)
    (per : ZephyrLocal L f) (le : ∀x,f x≤1) (nonneg : 0≤r)
    (whole : ∑ x∈range L,f x ≤ (L:ℚ)*r) (u N : ℕ) :
    ∑ x∈range N,f ((x+1)*12+u) ≤ (N:ℚ)*r+L := by
  apply zephyr_tail (f:=fun x => f (x*12+u)) pos
    (fun {_ _} eq => per ((eq.mul_right 12).add_right u)) (fun _ => le _) nonneg
  rw [zephyr_affine pos co per u]
  exact whole

#print axioms aster_coprime
#print axioms aster_tail

end FiveSeedForest
