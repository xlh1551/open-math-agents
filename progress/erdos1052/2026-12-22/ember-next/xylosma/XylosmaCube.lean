import XylosmaExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xylosma_cube (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q) :
    2*2^(m-2)<(q-2^(m-2))^3 := by
  have data := waterlily_sweet bad H
  have mp := data.high
  have low := data.low
  have oh : bayHeight d%2=1 := by have := data.phase;omega
  have odd := (glad_phase H oh).2.1
  by_contra! close
  by_cases two : m=2
  · rw [two] at low close
    have le := Nat.pow_le_pow_left (by omega : 2≤q-2^(2-2)) 3
    omega
  have ev := dvd_pow_self 2 (by omega : m-2≠0)
  obtain ⟨qr,sq⟩ := xylosma_read data (Nat.add_sub_of_le low.le).symm (by omega) close
  exact xylosma_exclude H oh mp qr sq

theorem xylosma_prime (bad : PoppyBad e d) (ep : e.Prime) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    ∃ m q k, GingerRecord e d j h u g m q k ∧
      2*2^(m-2)<(q-2^(m-2))^3 ∧ 2^m<(2^m-q)^2 := by
  obtain ⟨m,q,k,H,_⟩ := dog_prime bad ep
  have sw := queenflower_sweet bad H
  exact ⟨m,q,k,H,xylosma_cube bad sw,waterlily_lower_square bad sw⟩

#print axioms xylosma_cube
#print axioms xylosma_prime

end FiveSeedForest
