import KerriaUnbounded

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lotus_single (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (high : 3*e+40≤13*F.cost m) :
    ∀ p∈F.leaves, p=m := by
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  intro p pm
  by_contra ne
  rcases le_or_gt (2*F.width) e with narrow|wide
  · have := (peony_multiple F mm least dvd narrow pm ne).2
    omega
  exact (Nat.not_lt.mpr high) (nettle_multiple_height F mm least dvd proper wide pm ne)

theorem lotus_phase {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (high : 3*padicValNat 2 n+40≤13*bayHeight d) : bayHeight d%4=1 := by
  obtain ⟨F,m,_,val,_,mm,least,prime,_,ht,eq⟩ := camellia_decode D free
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have dvd : F.value∣2^(padicValNat 2 n)+1 := by rw [val];exact free.2.1
  have big := nettle_value_large F mm least
  rw [ht] at high
  have single := lotus_single F mm least odd dvd high
  have path := (nettle_path F mm single big).2
  have root := (camellia_mod (wattle_path F prime mm single big odd dvd)).1
  have five := iris_node_five F mm single path prime (by omega) mm
  have rem := nerine_cycle (bayHeight d)
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  have pos : 0<2^bayHeight d := by positivity
  by_contra no
  rw [show bayHeight d%4=3 by omega] at rem
  omega

#print axioms lotus_single
#print axioms lotus_phase

end FiveSeedForest
