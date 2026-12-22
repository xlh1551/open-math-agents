import FernDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_finite : ∀u∈range 11,∀q∈range 69,
    u%2=1 → q%8=1 → 2*2^u<q^2 → 4*q^2≤11*2^u → 2^u≤25*q →
      (u=5 ∧ q=9) ∨ (u=7 ∧ q=17) ∨ (u=9 ∧ q=33) := by decide +kernel

theorem fern_forbid : ∀w∈ivyBase 8,w%64≠24 := by decide +kernel

theorem fern_tiny (up : 0<u) (big : 1<q) (odd : u%2=1) (res : d%8=1)
    (eq : 2^u*elmDistance d (2^j)^2+1=d*q)
    (lo : 2*2^u<q^2) (hi : 4*q^2≤11*2^u) :
    (u=5 ∧ q=9) ∨ (u=7 ∧ q=17) := by
  obtain ⟨H,low,_,bh,am⟩ := fern_terminal up big eq (by omega)
  have aux : 16*(H-1)^2≤11*H^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^u)
    nlinarith only [am,Nat.mul_le_mul_right (H^2) hi]
  have small : H≤5 := by
    by_contra! no
    have z := Nat.mul_le_mul (by omega : 5≤H-1) (by omega : 5≤H-1)
    have w := Nat.mul_le_mul_right (H-1) (by omega : 5≤H-1)
    rw [show H=H-1+1 by omega] at aux
    rw [show H-1+1-1=H-1 by omega] at aux
    nlinarith only [aux,z,w,show 5≤H-1 by omega]
  have bound : 2^u≤25*q := by
    nlinarith only [bh,Nat.mul_le_mul_left q (Nat.pow_le_pow_left small 2)]
  have room : q<69 := by
    by_contra! no
    nlinarith only [hi,bound,no]
  have lim : u<11 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have large : 3≤u := by
    by_contra! no
    rw [show u=1 by omega] at hi
    have oq := Nat.odd_iff.mp (acacia_odd eq up)
    nlinarith only [hi,show 3≤q by omega]
  rcases fern_finite u (mem_range.mpr lim) q (mem_range.mpr room) odd
    (fern_eight res eq large) lo hi bound with ok|ok|⟨rfl,rfl⟩
  · exact Or.inl ok
  · exact Or.inr ok
  interval_cases H <;> omega

#print axioms fern_finite
#print axioms fern_forbid
#print axioms fern_tiny

end FiveSeedForest
