import FernUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_single (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) (proper : F.value<2^e+1)
    (single : ∀p∈F.leaves,p=m) : 4*F.cost m≤e+1 := by
  obtain ⟨dm,path⟩ := nettle_path F mm single (nettle_value_large F mm least)
  obtain ⟨res,big⟩ := fern_path F path dm odd dvd
  have near := sage_single F mm least single
  rcases le_or_gt (2*F.width) e with lo|hi
  · obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le lo
    obtain ⟨q,H⟩ := peony_lower F mm least dvd split
    exact fern_lower H odd res near
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper hi
  have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have div : 3∣f := by
    rw [←H.df] at three
    exact (Nat.prime_three.dvd_mul.mp three).resolve_left (by have := F.residue _ dm;omega)
  have high := nettle_bound F path dm H.ex H.lt div (by have := H.oq;omega) H.small
  exact fern_upper H odd res big high near

#print axioms fern_single

end FiveSeedForest
