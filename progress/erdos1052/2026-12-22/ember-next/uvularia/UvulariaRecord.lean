import UvulariaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem uvularia_record (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k)
    (rep : (A:ℤ)*e=C*2^a+c) (co : c.natAbs≤2^L)
    (oa : Odd A) (oc : Odd C) (ac : A≤2^L) (cc : C≤2^L)
    (ap : 2≤a) (la : L<a) (far : a+2≤u) :
    2*a+3*Nat.log 2 a≤u+g+4*L+3*Nat.log 2 (2*g+3)+163 := by
  let r := u-a
  let B := max (2*L+r) (L+m)
  let w := min a r
  let t := u-2*w
  let x := u+g+4*L+2-2*a
  have D := queenflower_sweet bad H
  have split : u=a+r := by unfold r;omega
  obtain ⟨le,Δ,bd,md⟩ := uvularia_data H D.gap rep co ap la ac oc split (by omega)
    (show B=max (2*L+r) (L+m) from rfl) (min_le_left _ _) (min_le_right _ _)
  obtain ⟨sp,xe,large,tb,cost,time⟩ := uvularia_costs (x:=x) (w:=w) (t:=t) split H.scale
    (show B=max (2*L+r) (L+m) from rfl) le rfl rfl rfl
  obtain ⟨ps,size⟩ := uvularia_radius ac cc co bd le large cost
  have op : Odd ((A*C:ℕ):ℤ) := by exact_mod_cast oa.mul oc
  have rate := tuberose_equal bad D sp op ps size md
  have high := uvularia_wrap ap rfl time tb rate
  omega

#print axioms uvularia_record

end FiveSeedForest
