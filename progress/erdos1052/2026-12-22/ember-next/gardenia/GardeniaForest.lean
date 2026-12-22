import GardeniaUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_wide (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (single : ∀p∈F.leaves,p=m) (hi : e<2*F.width) :
    let u := elmDistance e (2*F.width)
    u≤e+4-4*F.cost m+2 ∧ u^2<(2*e-u)*(e+4-4*F.cost m) := by
  have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have proper : F.value<2^e+1 := by
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  obtain ⟨dm,path⟩ := nettle_path F mm single (nettle_value_large F mm least)
  obtain ⟨res,big⟩ := fern_path F path dm odd dvd
  have near := sage_single F mm least single
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper hi
  have div : 3∣f := by
    rw [←H.df] at three
    exact (Nat.prime_three.dvd_mul.mp three).resolve_left (by have := F.residue _ dm;omega)
  have high := nettle_bound F path dm H.ex H.lt div (by have := H.oq;omega) H.small
  dsimp only
  rw [show elmDistance e (2*F.width)=F.width-a by unfold elmDistance;have := H.split;omega]
  exact gardenia_upper H odd res big high near

theorem gardenia_narrow (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (lo : 2*F.width≤e) :
    let u := elmDistance e (2*F.width)
    u^2<(2*e-u)*(e+4-4*F.cost m) := by
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le lo
  dsimp only
  rw [show elmDistance e (2*F.width)=u by unfold elmDistance;omega]
  by_cases single : ∀p∈F.leaves,p=m
  · obtain ⟨q,H⟩ := peony_lower F mm least dvd split
    have legal := wattle_ivy (wattle_path F prime mm single (nettle_value_large F mm least) odd dvd)
    exact gardenia_lower H odd legal (sage_single F mm least single)
  push Not at single
  obtain ⟨p,pm,ne⟩ := single
  have := fern_width F mm least pm ne
  have := Nat.odd_iff.mp odd
  exact gardenia_easy (by omega) (by omega) (by omega)

#print axioms gardenia_wide
#print axioms gardenia_narrow

end FiveSeedForest
