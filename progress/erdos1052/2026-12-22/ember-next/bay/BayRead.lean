import BayForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- The same numerical decoders as in CedarDecode. -/
def bayWidth (d : ℕ) := Nat.log 2 d+1

def bayHeight (d : ℕ) :=
  let c := bayWidth d
  let t := c-Nat.log 2 (2^c-d)
  if t%2=1 then t else t+1

theorem bay_read (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) :
    bayWidth F.value=F.width ∧ bayHeight F.value=F.cost m := by
  obtain ⟨big,hc,lo,hi,cap⟩ := nettle_interval F mm least rfl rfl rfl
  have odd := (nettle_leaf F (nettle_least F mm least)).2.2
  have pos : 0<2^F.width-F.value := (show 0<2^(F.width-F.cost m) by positivity).trans_le lo
  have below : F.value<2^F.width := by omega
  have pw : 2^F.width=2^(F.width-1)*2 := by rw [←pow_succ,show F.width-1+1=F.width by omega]
  have floor : 2^(F.width-1)≤F.value := by omega
  have w : bayWidth F.value=F.width := by
    unfold bayWidth
    rw [Nat.log_eq_of_pow_le_of_lt_pow floor (by rwa [show F.width-1+1=F.width by omega])]
    omega
  have a := Nat.le_log_of_pow_le (by decide : 1<2) lo
  have b := Nat.log_lt_of_lt_pow pos.ne' hi
  have r := Nat.odd_iff.mp odd
  refine ⟨w,?_⟩
  unfold bayHeight
  rw [w]
  dsimp only
  split <;> omega

variable {U : Finset ℕ}

theorem bay_decode (H : BayBalance U j d) (big : 1<d) :
    ∃(F : NettleForest) (m : ℕ), F.nodes=U ∧ F.value=d ∧ F.cost=bayCost ∧
      F.width=j ∧ m∈F.nodes ∧ (∀p∈F.nodes,m≤p) ∧
      bayWidth d=F.width ∧ bayHeight d=F.cost m := by
  obtain ⟨F,nodes,cost,_,width,value⟩ := bay_forest H
  have nz : F.nodes.Nonempty := by
    by_contra! nil
    rw [←value] at big
    simp [NettleForest.value,NettleForest.roots,nil] at big
  obtain ⟨m,mm,least⟩ := F.nodes.exists_min_image id nz
  have read := bay_read F mm least
  rw [value] at read
  exact ⟨F,m,nodes,value,cost,width,mm,least,read⟩

#print axioms bay_read
#print axioms bay_decode

end FiveSeedForest
