import HibiscusLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_narrow (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (lo : 2*F.width≤e) :
    let u := elmDistance e (2*F.width)
    u^2<(2*e-u)*(e+4-4*F.cost m) := by
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le lo
  dsimp only
  rw [show elmDistance e (2*F.width)=u by unfold elmDistance;omega]
  by_cases single : ∀p∈F.leaves,p=m
  · obtain ⟨q,H⟩ := peony_lower F mm least dvd split
    obtain ⟨dm,path⟩ := nettle_path F mm single (nettle_value_large F mm least)
    have res := (fern_path F path dm odd dvd).1
    exact hibiscus_lower H odd res (sage_single F mm least single)
  push Not at single
  obtain ⟨p,pm,ne⟩ := single
  have := fern_width F mm least pm ne
  have := Nat.odd_iff.mp odd
  exact gardenia_easy (by omega) (by omega) (by omega)

theorem hibiscus_all_forests (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) :
    let u := elmDistance e (2*F.width)
    u^2+(2*e-u)*(4*F.cost m)<(2*e-u)*(e+4) := by
  intro u
  have main : u^2<(2*e-u)*(e+4-4*F.cost m) := by
    rcases le_or_gt (2*F.width) e with lo|hi
    · exact hibiscus_narrow F mm least odd dvd lo
    exact hibiscus_upper F mm least odd dvd hi
  rw [Nat.mul_sub] at main
  omega

#print axioms hibiscus_narrow
#print axioms hibiscus_all_forests

end FiveSeedForest
