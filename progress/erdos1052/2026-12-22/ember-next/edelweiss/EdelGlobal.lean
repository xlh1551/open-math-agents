import EdelCumulative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_global_five (hp : 1≤X) :
    edelPrefix (fun k => 3*k) X ⊆ range (X+1) ∧
    (edelPrefix (fun k => 3*k) X).card^10≤2^183*X^9 ∧
    ∀e,e≤X → e∉edelPrefix (fun k => 3*k) X → Odd e →
    ∀(F : NettleForest), (∀x∈F.nodes,Nat.Prime x) → F.value∣2^e+1 →
    ∀m∈F.nodes,(∀p∈F.nodes,m≤p) → e+32≤2*F.width+5*Nat.log 2 e →
      4*F.cost m+Nat.log 2 e≤e+15 := by
  refine ⟨fun e he => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp he).2),edel_prefix_five hp,?_⟩
  intro e hi away odd F prime dvd m mm least band
  obtain ⟨k,hk,low,up,lg,out⟩ := edel_block _ hi away
  have size := edel_log_size hk
  have log := Nat.log_pow (by decide : 1<2) k
  have room := edel_room size
  have result := (edel_uniform (t:=3*k) size (by omega) (by omega)).2
  exact result e low up out odd F prime dvd m mm least (by omega)

theorem edel_global_wide (hp : 1≤X) :
    edelPrefix (fun k => 13*k/4) X ⊆ range (X+1) ∧
    (edelPrefix (fun k => 13*k/4) X).card^40≤2^708*X^39 ∧
    ∀e,e≤X → e∉edelPrefix (fun k => 13*k/4) X → Odd e →
    ∀(F : NettleForest), (∀x∈F.nodes,Nat.Prime x) → F.value∣2^e+1 →
    ∀m∈F.nodes,(∀p∈F.nodes,m≤p) → 2*e+73≤4*F.width+11*Nat.log 2 e →
      4*F.cost m+Nat.log 2 e≤e+15 := by
  refine ⟨fun e he => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp he).2),edel_prefix_wide hp,?_⟩
  intro e hi away odd F prime dvd m mm least band
  obtain ⟨k,hk,low,up,lg,out⟩ := edel_block _ hi away
  have size := edel_log_size hk
  have log := Nat.log_pow (by decide : 1<2) k
  have room := edel_room size
  have result := (edel_uniform (t:=13*k/4) size (by omega) (by omega)).2
  exact result e low up out odd F prime dvd m mm least (by omega)

#print axioms edel_global_five
#print axioms edel_global_wide

end FiveSeedForest
