import HeatherMultiplier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

structure HeatherRecord (e d j h u v m q k : ℕ) (r : ℤ) : Prop
    extends FreesiaWitness e d j h u v m q r where
  dist : Nat.log 2 e<u
  far : 10≤v
  small : 128*q<2^u
  eq : (q:ℤ)+e*k=1+2*(2^v-r)^2
  below : 2^u<2*(e*k)
  above : e*k<2*2^u
  lowerK : 2^(u-Nat.log 2 e)<4*k
  upperK : k<2^(u-Nat.log 2 e+1)

theorem heather_record (bad : PoppyBad e d) (res : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) :
    ∃ v m q k, HeatherRecord e d (bayWidth d) (bayHeight d) (e-2*bayWidth d) v m q k r := by
  obtain ⟨v,m,q,H⟩ := freesia_witness bad res sm
  have gap := (freesia_failure bad res sm).1
  have wide : Nat.log 2 e<e-2*bayWidth d := by omega
  obtain ⟨k,eq,lo,hi⟩ := heather_exists H wide
  obtain ⟨far,small⟩ := heather_cap H wide
  obtain ⟨lk,hk⟩ := heather_k (by omega) wide.le lo hi
  exact ⟨v,m,q,k,H,wide,far,small,eq,lo,hi,lk,hk⟩

#print axioms heather_record

end FiveSeedForest
