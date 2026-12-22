import HibiscusResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_equality (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (eq : e+1=4*F.cost m) :
    let h := F.cost m
    2*F.width<e ∧ e%16=3 ∧ 7≤h ∧ (h%20=1 ∨ h%20=9 ∨ h%20=13) ∧
    (2*2^h-3).Prime ∧ (4*2^h-7).Prime := by
  have side : 2*F.width<e := by
    have := Nat.odd_iff.mp odd
    by_contra! no
    have := hibiscus_strict F mm least odd dvd (by omega)
    omega
  have single : ∀p∈F.leaves,p=m := by
    intro p pm
    by_contra ne
    have := fern_width F mm least pm ne
    omega
  obtain ⟨p1,p2,ph⟩ := gardenia_low_edge F mm least prime odd dvd single side.le eq
  obtain ⟨step,big,oh⟩ := nettle_leaf F (nettle_least F mm least)
  have hp : (F.cost m).Prime := by
    by_contra composite
    obtain ⟨r,rv,lo,hi⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2≤F.cost m) composite
    have divides := Nat.pow_sub_one_dvd_pow_sub_one 2 rv
    rw [←step,Nat.add_sub_cancel] at divides
    have smaller := (Nat.pow_lt_pow_iff_right (by decide : 1< (2:ℕ))).mpr hi
    have larger := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤r by omega)
    rcases (Nat.dvd_prime (prime m mm)).mp divides with one | all <;> omega
  obtain ⟨high,mod20⟩ := hibiscus_residue big oh hp p1 p2
  have := ph high
  exact ⟨side,by omega,high,mod20,p1,p2⟩

#print axioms hibiscus_equality

end FiveSeedForest
