import IrisGeneral

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_ivy (legal : Ivy (d-1)) (big : 1<d) (odd : Odd e)
    (dvd : d∣2^e+1) (split : e=2*j+u) (bd : elmDistance d (2^j)*2^i≤2^j) :
    4*i<e ∧ 2*u^2<(3*e+u)*(e-4*i) := by
  obtain ⟨res,_,large⟩ := fern_ivy legal big odd dvd
  have up : 0<u := by have := Nat.odd_iff.mp odd;omega
  have lim : elmDistance d (2^j)≤2^j :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0<2^i)).trans bd
  have j6 : 6≤j := by
    by_contra! low
    have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤5)
    unfold elmDistance at lim
    omega
  by_cases easy : 2*i≤j
  · exact ⟨by omega,iris_easy up (by omega) (by omega)⟩
  have cap := (Nat.mul_le_mul_left (elmDistance d (2^j))
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4 ≤ i))).trans bd
  have close : 4*elmDistance d (2^j)<d := by unfold elmDistance at cap ⊢;omega
  have below := fern_below legal (by omega) close res
  have delta : elmDistance d (2^j)=2^j-d := by unfold elmDistance;omega
  obtain ⟨q,eq⟩ := peony_order below.le dvd split
  obtain ⟨h,H,near⟩ := fern_decode big dvd split (q:=q) (by rw [delta];exact eq) below close
  rw [delta] at bd
  have := gardenia_exponent H res bd
  have := fern_lower H odd res near
  exact ⟨by omega,(iris_general H odd legal near).trans_le (Nat.mul_le_mul_left _ (by omega))⟩

theorem iris_narrow (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (lo : 2*F.width≤e) :
    let u := elmDistance e (2*F.width)
    2*u^2<(3*e+u)*(e+4-4*F.cost m) := by
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le lo
  dsimp only
  rw [show elmDistance e (2*F.width)=u by unfold elmDistance;omega]
  by_cases single : ∀p∈F.leaves,p=m
  · obtain ⟨q,H⟩ := peony_lower F mm least dvd split
    have legal := wattle_ivy (wattle_path F prime mm single (nettle_value_large F mm least) odd dvd)
    exact iris_general H odd legal (sage_single F mm least single)
  push Not at single
  obtain ⟨p,pm,ne⟩ := single
  have := fern_width F mm least pm ne
  have := Nat.odd_iff.mp odd
  exact iris_easy (by omega) (by omega) (by omega)

#print axioms iris_ivy
#print axioms iris_narrow

end FiveSeedForest
