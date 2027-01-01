import Bluebell53Bound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Intervals for the first selected minimum. Each cut belongs to the right interval. -/
def blbA (u : ℕ) : ℕ :=
  if u < 5936017 then
    if u < 3483133 then
      if u < 672781 then 0 else 1
    else
      if u < 4142797 then 2 else 3
  else
    if u < 31236853 then
      if u < 13229521 then 4 else 5
    else
      if u < 67687267 then 6 else 7

theorem blb_a (u : ℕ) : blbA u < 8 := by
  unfold blbA
  split_ifs <;> decide

#print axioms blb_a

/-- Intervals for the second selected minimum. Each cut belongs to the right interval. -/
def blbB (u : ℕ) : ℕ :=
  if u < 699084913 then
    if u < 441093181 then
      if u < 43952281 then
        if u < 24475153 then 0 else 1
      else
        if u < 74039281 then 2 else 3
    else
      if u < 524346481 then
        if u < 469220977 then 4 else 5
      else
        if u < 583975297 then 6 else 7
  else
    if u < 1872596953 then
      if u < 1202706877 then
        if u < 955444981 then 8 else 9
      else
        if u < 1406746357 then 10 else 11
    else
      if u < 2909756497 then
        if u < 2287517653 then 12 else 13
      else
        if u < 3753454981 then 14 else 15

theorem blb_b (u : ℕ) : blbB u < 16 := by
  unfold blbB
  split_ifs <;> decide

#print axioms blb_b

end FiveSeedForest
