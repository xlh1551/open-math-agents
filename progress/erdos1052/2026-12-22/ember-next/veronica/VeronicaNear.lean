import VeronicaSeparation

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c : ℤ}

theorem veronica_near (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k)
    (rep : (A:ℤ)*e=C*2^a+c) (co : c.natAbs≤2^L)
    (oa : Odd A) (oc : Odd C) (ac : A≤2^L)
    (ap : 2≤a) (la : L<a) (near : u≤a+1) :
    u≤2*L+g+2 ∧ a≤3*L+g ∧ 2*a+2≤u+g+4*L := by
  have gp := (queenflower_sweet bad H).gap
  have scale := H.scale
  have low := (Nat.le_mul_of_pos_left _ oc.pos).trans (uvularia_low oc.pos ap la rep co)
  obtain ⟨a1,ks⟩ := veronica_range H low ac near
  obtain ⟨es,et⟩ := veronica_defect bad H
  suffices u≤2*L+g+2 by omega
  by_cases eq : A*2^u=C*k*2^a
  · obtain ⟨_,_,id⟩ := veronica_resonance H oa near eq rep
    have val := congrArg Int.natAbs id
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,show (-2:ℤ).natAbs=2 by decide] at val
    have bound := Nat.le_mul_of_pos_left ((2:ℤ)^u-e*k).natAbs oc.pos
    have big : 2^m<2^(L+5) := by
      rw [pow_add]
      have := Nat.one_le_pow L 2 (by decide)
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp big
    omega
  exact veronica_cut _ et ks ac co (veronica_separation H near eq rep) scale gp

#print axioms veronica_near

end FiveSeedForest
