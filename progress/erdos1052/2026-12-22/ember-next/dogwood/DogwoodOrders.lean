import DogwoodInverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dog_match (inv : q*d ≡ 1 [MOD 2^u]) (room : w≤u) :
    (q ≡ 1 [MOD 2^w]) ↔ (d ≡ 1 [MOD 2^w]) := by
  have hit := inv.of_dvd (pow_dvd_pow _ room)
  constructor
  · intro h
    simpa only [one_mul] using (h.mul_right d).symm.trans hit
  intro h
  simpa only [mul_one] using (h.mul_left q).symm.trans hit

theorem dog_equation (eq : XenonEq e u q k) (room : w≤u) (cut : w≤(u+3)/2) :
    (q ≡ 1 [MOD 2^w]) ↔ (e*k ≡ 2 [MOD 2^w]) := by
  have a : 2^u ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ room)
  have b : 2^((u+3)/2) ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ cut)
  have hit : q+e*k ≡ 1+2 [MOD 2^w] := by
    rcases eq with ⟨_,f⟩|⟨_,f⟩
    · have sum := b.add_right q
      have aux := (sum.add_right (e*k)).symm
      rw [f,zero_add] at aux
      exact aux.trans (a.add_left 3)
    rw [f]
    exact (a.add_left 3).add b
  exact ⟨fun h => Nat.ModEq.add_left_cancel h hit,fun h => Nat.ModEq.add_right_cancel h hit⟩

theorem dog_le (yp : c<y)
    (hit : y ≡ c [MOD 2^(padicValNat 2 (x-b))]) :
    padicValNat 2 (x-b) ≤ padicValNat 2 (y-c) := by
  exact (padicValNat_dvd_iff_le (by omega : y-c≠0)).mp
    ((Nat.modEq_iff_dvd' yp.le).mp hit.symm)

#print axioms dog_match
#print axioms dog_equation
#print axioms dog_le

end FiveSeedForest
