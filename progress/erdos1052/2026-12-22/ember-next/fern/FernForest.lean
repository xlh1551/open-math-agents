import FernCases

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_forest (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) : 4*F.cost m≤e+1 := by
  have oe := Nat.odd_iff.mp odd
  have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have res := nettle_value_three F
  have proper : F.value<2^e+1 := by
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  by_cases single : ∀p∈F.leaves,p=m
  · exact fern_single F mm least odd dvd proper single
  push Not at single
  obtain ⟨p,pm,ne⟩ := single
  by_contra! bad
  have width := fern_width F mm least pm ne
  obtain ⟨_,ht,oh⟩ := nettle_leaf F (nettle_least F mm least)
  have hi : e<2*F.width := by omega
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper hi
  have split := H.split
  have lt := H.lt
  have bd := ulex_bound F mm least (Or.inl odd) dvd
  rw [show elmDistance e (2*F.width)=F.width-a by unfold elmDistance;omega] at bd
  have side : 4*F.cost m≤e+5 := by
    by_contra! no
    rw [show e+6-4*F.cost m=0 by omega,mul_zero] at bd
    omega
  have cap := sage_cap F mm least
  have limit := fern_pair_cap H width (by omega) cap
  obtain ⟨Z,hit,size⟩ := nettle_pair F mm least rfl rfl rfl H pm ne
  have minbd := nettle_minimum H hit size
  have short : min (F.width-a) (F.cost m) < F.width-2*F.cost m+5 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    omega
  exact fern_pair_test H cap (fern_pair_cases oe (Nat.odd_iff.mp oh) (by omega)
    width ht (by omega) (by omega) bd)

open FiveNoFive FiveSuccessorCatalog

theorem fern_candidate {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    4*bayHeight d≤padicValNat 2 n+1 := by
  obtain ⟨F,m,_,val,_,mm,least,_,_,ht,_⟩ := camellia_decode D free
  have res := D.residue
  rw [ht]
  exact fern_forest F mm least (Nat.odd_iff.mpr (by omega)) (by rw [val];exact free.2.1)

#print axioms fern_forest
#print axioms fern_candidate

end FiveSeedForest
