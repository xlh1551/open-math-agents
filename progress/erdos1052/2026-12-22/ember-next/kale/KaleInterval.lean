import KaleScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def kaleBounds (n k i E : ℕ) : Prop :=
  E ≤ k*n^i/256^(i-1) ∧ kaleHi n k i E ≤ 131072

instance (n k i E : ℕ) : Decidable (kaleBounds n k i E) := by
  unfold kaleBounds
  infer_instance

theorem kale_bounds (lo : 256≤n) (hi : n≤511) :
    kaleBounds n 1 2 2 ∧ kaleBounds n 9 3 6 ∧ kaleBounds n 11 4 18 := by
  have check : ∀ x : Fin 256, kaleBounds (256+x.val) 1 2 2 ∧
      kaleBounds (256+x.val) 9 3 6 ∧ kaleBounds (256+x.val) 11 4 18 := by decide +kernel
  simpa only [show 256+(n-256)=n by omega] using check ⟨n-256,by omega⟩

def kaleSign (neg : Bool) (Z : ℤ) := if neg then -Z else Z

theorem kale_interval {P : ℤ} (neg : Bool) (dp : 0<D) (ip : 0 < i)
    (low : n*H≤256*N) (high : 256*N≤(n+1)*H) (id : R*H^i=256*D)
    (cap : kaleBounds n k i E)
    (err : |kaleSign neg P*(D:ℤ)-((k*N^i*R : ℕ):ℤ)|≤(E:ℤ)*D)
    (word : kaleWord 13 (P%131072).toNat=true) :
    kaleHit neg n k i E=true := by
  obtain ⟨l,r⟩ := kale_scaled k ip low high id
  obtain ⟨a,b⟩ := kale_floor dp (by positivity) l r err
  obtain ⟨c,d⟩ := cap
  unfold kaleHi at d
  refine kale_hit (x := (kaleSign neg P).toNat) neg (by unfold kaleLo;omega)
    (by unfold kaleHi;omega) ?_
  convert word using 2
  cases neg <;> simp only [kaleSign,Bool.false_eq_true,if_false,if_true] at a b ⊢ <;> omega

#print axioms kale_bounds
#print axioms kale_interval

end FiveSeedForest
