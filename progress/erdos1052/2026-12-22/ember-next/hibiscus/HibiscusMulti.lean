import HibiscusPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_short (ap : 2≤a) (_ha : h≤a+1) (small : u≤h)
    (cap : 2*h≤a+4) (height : 4*h≤2*a+u+1) :
    u^2<(4*a+u)*(2*a+u+4-4*h) := by
  let g := 2*a+u+4-4*h
  have gp : 3≤g := by unfold g;omega
  have ug : u≤g+4 := by unfold g;omega
  change u^2<(4*a+u)*g
  nlinarith only [Nat.mul_le_mul_left u ug,Nat.mul_le_mul_left a gp,show u<3*a by omega]

theorem hibiscus_multi (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) (hi : e<2*F.width)
    (pm : p∈F.leaves) (ne : p≠m) :
    let u := elmDistance e (2*F.width)
    u^2<(2*e-u)*(e+4-4*F.cost m) := by
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper hi
  obtain ⟨ap,ha,x,eq,pos,od,cap⟩ := hibiscus_delta H (ulex_cap F mm least)
  obtain ⟨_,ht,oh⟩ := nettle_leaf F (nettle_least F mm least)
  have split := H.split
  have lt := H.lt
  have width := fern_width F mm least pm ne
  have height := fern_forest F mm least odd dvd
  have near := sage_cap F mm least
  have lim := fern_pair_cap H width (by omega) near
  obtain ⟨Z,hit,size⟩ := nettle_pair F mm least rfl rfl rfl H pm ne
  have minbd := nettle_minimum H hit size
  have short : min (F.width-a) (F.cost m) < F.width-2*F.cost m+5 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    omega
  have old := ulex_bound F mm least (Or.inl odd) dvd
  dsimp only
  rw [show elmDistance e (2*F.width)=F.width-a by unfold elmDistance;omega] at old ⊢
  by_cases low : F.width-a≤F.cost m
  · rw [show 2*e-(F.width-a)=4*a+(F.width-a) by omega,
      show e+4-4*F.cost m=2*a+(F.width-a)+4-4*F.cost m by omega]
    exact hibiscus_short ap ha low (by omega) (by omega)
  rw [min_eq_right (by omega : F.cost m≤F.width-a)] at minbd
  exact hibiscus_arithmetic H odd (nettle_value_three F) ht oh width ap ha eq pos od cap
    (by omega) (by omega) (fun high => hibiscus_pair H near high ha width minbd) height old

#print axioms hibiscus_short
#print axioms hibiscus_multi

end FiveSeedForest
