import KaleWest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kale_table : ∀ i : Fin 256, ∀ a b : Bool, kaleRow (256+i.val) a b = false := by
  intro i a b
  by_cases h0 : i.val<32
  · exact kale_chunk0 ⟨i.val,h0⟩ a b
  by_cases h1 : i.val<64
  · rw [show 256+i.val=288+(i.val-32) by omega]
    exact kale_chunk1 ⟨i.val-32,by omega⟩ a b
  by_cases h2 : i.val<96
  · rw [show 256+i.val=320+(i.val-64) by omega]
    exact kale_chunk2 ⟨i.val-64,by omega⟩ a b
  by_cases h3 : i.val<128
  · rw [show 256+i.val=352+(i.val-96) by omega]
    exact kale_chunk3 ⟨i.val-96,by omega⟩ a b
  by_cases h4 : i.val<160
  · rw [show 256+i.val=384+(i.val-128) by omega]
    exact kale_chunk4 ⟨i.val-128,by omega⟩ a b
  by_cases h5 : i.val<192
  · rw [show 256+i.val=416+(i.val-160) by omega]
    exact kale_chunk5 ⟨i.val-160,by omega⟩ a b
  by_cases h6 : i.val<224
  · rw [show 256+i.val=448+(i.val-192) by omega]
    exact kale_chunk6 ⟨i.val-192,by omega⟩ a b
  rw [show 256+i.val=480+(i.val-224) by omega]
  exact kale_chunk7 ⟨i.val-224,by omega⟩ a b

theorem kale_scan (neg : Bool) (low : a≤x) (high : x<a+l)
    (ok : kaleWord 13 (if neg then (131072-x)%131072 else x%131072)=true) :
    kaleScan neg l a=true := by
  induction l generalizing a with
  | zero => omega
  | succ l ih =>
    rw [kaleScan,Bool.or_eq_true]
    by_cases same : a=x
    · exact Or.inl (by rwa [same])
    exact Or.inr (ih (by omega) (by omega))

theorem kale_hit (neg : Bool) (low : kaleLo n k i E≤x) (high : x≤kaleHi n k i E)
    (ok : kaleWord 13 (if neg then (131072-x)%131072 else x%131072)=true) :
    kaleHit neg n k i E=true :=
  kale_scan neg low (by omega) ok

theorem kale_forbid {a b : Bool} (lo : 256≤n) (hi : n≤511)
    (h1 : kaleHit a n 1 2 2=true) (h2 : kaleHit b n 9 3 6=true)
    (h3 : kaleHit a n 11 4 18=true) : False := by
  have := kale_table ⟨n-256,by omega⟩ a b
  simp only [kaleRow,show 256+(n-256)=n by omega,h1,h2,h3] at this
  contradiction

#print axioms kale_table
#print axioms kale_scan
#print axioms kale_hit
#print axioms kale_forbid

end FiveSeedForest
