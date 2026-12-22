import FernDecode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_edge (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (lower : 2*F.width≤e) :
    let h := F.cost m
    let X := 2^(F.width-h)
    let D := 2^F.width-F.value
    4*h≤e+1 ∧ (e+1=4*h → 7*X≤4*D) ∧ (e=4*h+1 → 5*X≤4*D) := by
  intro h X D
  have ht := fern_forest F mm least odd dvd
  refine ⟨ht,?_⟩
  by_cases edge : e≤4*F.cost m+1
  · have single : ∀p∈F.leaves,p=m := by
      intro p pm
      by_contra ne
      have := fern_width F mm least pm ne
      omega
    have big := nettle_value_large F mm least
    have legal := wattle_ivy (wattle_path F prime mm single big odd dvd)
    obtain ⟨res,third,_⟩ := fern_ivy legal big odd dvd
    obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le lower
    obtain ⟨q,H⟩ := peony_lower F mm least dvd split
    exact (fern_sharp H odd res third legal (sage_single F mm least single)).2
  unfold h
  omega

open FiveNoFive FiveSuccessorCatalog

theorem fern_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let h := bayHeight d
    let j := bayWidth d
    4*h≤e+1 ∧
    (2*j≤e →
      (e+1=4*h → 7*2^(j-h)≤4*(2^j-d)) ∧
      (e=4*h+1 → 5*2^(j-h)≤4*(2^j-d))) := by
  intro e h j
  refine ⟨fern_candidate D free,?_⟩
  obtain ⟨F,m,_,val,_,mm,least,prime,w,ht,_⟩ := camellia_decode D free
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have dv : F.value∣2^e+1 := by rw [val];exact free.2.1
  unfold j h
  rw [w,ht,←val]
  intro lower
  exact (fern_edge F mm least prime odd dv lower).2

#print axioms fern_edge
#print axioms fern_data

end FiveSeedForest
